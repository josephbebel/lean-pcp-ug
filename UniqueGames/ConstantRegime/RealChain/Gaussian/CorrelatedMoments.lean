import Gaussian.Measure.MeanComplex
import UniqueGames.LongCodeMOO.RealChain.FactorForms
import UniqueGames.LongCodeMOO.RealChain.Endpoint.Measurable
import UniqueGames.LongCodeMOO.RealChain.Ensemble.GaussianFactorMoments
import UniqueGames.LongCodeMOO.RealChain.MixedBasis
import Gaussian.Hypercontractivity.Contractions
import Gaussian.Hermite.Expansion.CorrelatedParseval
import Gaussian.Hermite.Multi.CorrelatedExpectation

/-!
# UniqueGames.ConstantRegime.RealChain.Gaussian.CorrelatedMoments

Coordinate-level correlated Gaussian moments used by the paper-real endpoint basis.

The endpoint Parseval frontier needs the two-copy analogue of the one-copy
`gaussianMeanC` orthogonality lemmas.  This file starts with the stable base
facts: correlated real coordinate covariance and its complex-valued wrapper.
-/

namespace UniqueGames.ConstantRegime

open Gaussian
open MeasureTheory ProbabilityTheory Gaussian
open scoped ComplexConjugate

noncomputable section

@[simp] lemma hermiteNormalizedMulti_unitMultiIndex_eq_apply'
    {n : ℕ} (j : Fin n) (z : Fin n → ℝ) :
    hermiteNormalizedMulti (n := n) (unitMultiIndex (n := n) j) z = z j := by
  have hden :
      ∏ i : Fin n, Real.sqrt (((unitMultiIndex (n := n) j) i).factorial : ℝ) = 1 := by
    have hsqrt :
        ∀ i : Fin n, Real.sqrt (((unitMultiIndex (n := n) j) i).factorial : ℝ) = 1 := by
      intro i
      by_cases hij : i = j
      · subst hij
        simp [unitMultiIndex]
      · simp [unitMultiIndex, Ne.symm hij]
    simp [hsqrt]
  rw [hermiteNormalizedMulti, hermiteMulti_unitMultiIndex, hden]
  simp

lemma gaussianExpectation_coord_mul_coord_eq_ite
    {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (i j : Fin n) :
    Gaussian.gaussianExpectation (n := n) ρ (fun x y => x i * y j) =
      if i = j then ρ else 0 := by
  have hcorr :=
    correlatedExpectation_hermiteNormalizedMulti
      (n := n) (unitMultiIndex (n := n) i) (unitMultiIndex (n := n) j) ρ hρ
  have hrewrite :
      Gaussian.gaussianExpectation (n := n) ρ
        (fun x y =>
          hermiteNormalizedMulti (n := n) (unitMultiIndex (n := n) i) x *
            hermiteNormalizedMulti (n := n) (unitMultiIndex (n := n) j) y)
        =
      Gaussian.gaussianExpectation (n := n) ρ (fun x y => x i * y j) := by
    congr 1
    funext x y
    rw [hermiteNormalizedMulti_unitMultiIndex_eq_apply',
      hermiteNormalizedMulti_unitMultiIndex_eq_apply']
  rw [← hrewrite]
  by_cases hij : i = j
  · subst hij
    rw [hcorr]
    rw [multiDegree_unitMultiIndex]
    simp
  · have hunit_ne :
        unitMultiIndex (n := n) i ≠ unitMultiIndex (n := n) j := by
      intro hunit
      have hcoord := congrFun hunit i
      simp [unitMultiIndex, Ne.symm hij] at hcoord
    rw [hcorr]
    simp [hunit_ne, hij]

/-- Complex-valued correlated Gaussian expectation. -/
noncomputable def gaussianExpectationC
    (n : ℕ) (ρ : ℝ) (F : (Fin n → ℝ) → (Fin n → ℝ) → ℂ) : ℂ :=
  ∫ xy : Fin n → ℝ × ℝ,
    F (fun i => (xy i).1) (fun i => (xy i).2)
      ∂Measure.pi (fun _ : Fin n => bivariateGaussian ρ)

lemma gaussianExpectationC_eq_of_pointwise
    {n : ℕ} {ρ : ℝ} {F G : (Fin n → ℝ) → (Fin n → ℝ) → ℂ}
    (hFG : ∀ x y, F x y = G x y) :
    gaussianExpectationC n ρ F = gaussianExpectationC n ρ G := by
  unfold gaussianExpectationC
  simp [hFG]

lemma gaussianExpectationC_ofReal
    {n : ℕ} (ρ : ℝ) (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) :
    gaussianExpectationC n ρ (fun x y => (F x y : ℂ)) =
      (Gaussian.gaussianExpectation (n := n) ρ F : ℂ) := by
  unfold gaussianExpectationC Gaussian.gaussianExpectation
  simpa using
    (integral_complex_ofReal
      (μ := Measure.pi (fun _ : Fin n => bivariateGaussian ρ))
      (f := fun xy : Fin n → ℝ × ℝ =>
        F (fun i => (xy i).1) (fun i => (xy i).2)))

lemma integrable_bivariate_coord_mul_coord
    {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (i j : Fin n) :
    Integrable (fun xy : Fin n → ℝ × ℝ => (xy i).1 * (xy j).2)
      (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
  have hρsq : ρ ^ (2 : ℕ) ≤ 1 := by nlinarith [hρ.1, hρ.2]
  have hXi :
      MemLp (fun xy : Fin n → ℝ × ℝ => (xy i).1) 2
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
    let hbase :=
      (hermiteNormalizedMulti_memLp_two_gaussianPi
        (n := n) (unitMultiIndex (n := n) i)).comp_measurePreserving
          (Gaussian.Hermite.measurePreserving_X (n := n) ρ)
    convert hbase using 1
    ext xy
    simp [Gaussian.Hermite.X]
  have hYj :
      MemLp (fun xy : Fin n → ℝ × ℝ => (xy j).2) 2
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
    let hbase :=
      (hermiteNormalizedMulti_memLp_two_gaussianPi
        (n := n) (unitMultiIndex (n := n) j)).comp_measurePreserving
          (Gaussian.measurePreserving_Y_of_sq_le_one (n := n) ρ hρsq)
    convert hbase using 1
    ext xy
    simp [Gaussian.Hermite.Y]
  exact MemLp.integrable_mul (p := 2) (q := 2) hXi hYj

lemma integrable_bivariate_coord_mul_conj_coord_complex
    {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (i j : Fin n) :
    Integrable
      (fun xy : Fin n → ℝ × ℝ => ((xy i).1 : ℂ) * conj ((xy j).2 : ℂ))
      (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
  refine (integrable_bivariate_coord_mul_coord (n := n) ρ hρ i j).ofReal.congr ?_
  filter_upwards with xy
  simp

lemma gaussianExpectationC_const
    {n : ℕ} (ρ : ℝ) (c : ℂ) :
    gaussianExpectationC n ρ (fun _ _ => c) = c := by
  unfold gaussianExpectationC
  rw [MeasureTheory.integral_const]
  rw [MeasureTheory.probReal_univ]
  exact one_smul ℝ c

lemma gaussianExpectationC_const_mul
    {n : ℕ} (ρ : ℝ) (c : ℂ) (F : (Fin n → ℝ) → (Fin n → ℝ) → ℂ) :
    gaussianExpectationC n ρ (fun x y => c * F x y) =
      c * gaussianExpectationC n ρ F := by
  unfold gaussianExpectationC
  simpa using
    (MeasureTheory.integral_const_mul
      (μ := Measure.pi (fun _ : Fin n => bivariateGaussian ρ))
      (r := c)
      (f := fun xy : Fin n → ℝ × ℝ =>
        F (fun i => (xy i).1) (fun i => (xy i).2)))

lemma gaussianExpectationC_left_eq_gaussianMeanC
    {n : ℕ} (ρ : ℝ) (F : (Fin n → ℝ) → ℂ)
    (hF : AEStronglyMeasurable F (_root_.gaussianPi n)) :
    gaussianExpectationC n ρ (fun x _y => F x) = gaussianMeanC n F := by
  let μ := Gaussian.Hermite.μbiv (n := n) ρ
  let X := Gaussian.Hermite.X (n := n)
  have hmp := Gaussian.Hermite.measurePreserving_X (n := n) ρ
  have hFmap : AEStronglyMeasurable F (Measure.map X μ) := by
    simpa [μ, X, hmp.map_eq, _root_.gaussianPi] using hF
  have hmap := MeasureTheory.integral_map hmp.measurable.aemeasurable hFmap
  rw [hmp.map_eq] at hmap
  unfold gaussianExpectationC gaussianMeanC
  change
    (∫ xy : Fin n → ℝ × ℝ, F (Gaussian.Hermite.X (n := n) xy)
      ∂Gaussian.Hermite.μbiv (n := n) ρ) =
      ∫ x : Fin n → ℝ, F x ∂_root_.gaussianPi n
  exact hmap.symm

lemma gaussianExpectationC_right_eq_gaussianMeanC
    {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (F : (Fin n → ℝ) → ℂ)
    (hF : AEStronglyMeasurable F (_root_.gaussianPi n)) :
    gaussianExpectationC n ρ (fun _x y => F y) = gaussianMeanC n F := by
  have hρsq : ρ ^ (2 : ℕ) ≤ 1 := by nlinarith [hρ.1, hρ.2]
  let μ := Gaussian.Hermite.μbiv (n := n) ρ
  let Y := Gaussian.Hermite.Y (n := n)
  have hmp := Gaussian.measurePreserving_Y_of_sq_le_one (n := n) ρ hρsq
  have hFmap : AEStronglyMeasurable F (Measure.map Y μ) := by
    simpa [μ, Y, hmp.map_eq, _root_.gaussianPi] using hF
  have hmap := MeasureTheory.integral_map hmp.measurable.aemeasurable hFmap
  rw [hmp.map_eq] at hmap
  unfold gaussianExpectationC gaussianMeanC
  change
    (∫ xy : Fin n → ℝ × ℝ, F (Gaussian.Hermite.Y (n := n) xy)
      ∂Gaussian.Hermite.μbiv (n := n) ρ) =
      ∫ y : Fin n → ℝ, F y ∂_root_.gaussianPi n
  exact hmap.symm

lemma gaussianExpectationC_coord_mul_coord_eq_ite
    {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (i j : Fin n) :
    gaussianExpectationC n ρ (fun x y => (x i : ℂ) * (y j : ℂ)) =
      ((if i = j then ρ else 0 : ℝ) : ℂ) := by
  have hrewrite :
      gaussianExpectationC n ρ (fun x y => (x i : ℂ) * (y j : ℂ)) =
        gaussianExpectationC n ρ (fun x y => ((x i * y j : ℝ) : ℂ)) := by
    apply gaussianExpectationC_eq_of_pointwise
    intro x y
    simp
  rw [hrewrite, gaussianExpectationC_ofReal]
  exact_mod_cast gaussianExpectation_coord_mul_coord_eq_ite (n := n) ρ hρ i j

lemma gaussianExpectationC_coord_mul_conj_coord_eq_ite
    {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (i j : Fin n) :
    gaussianExpectationC n ρ (fun x y => (x i : ℂ) * conj (y j : ℂ)) =
      ((if i = j then ρ else 0 : ℝ) : ℂ) := by
  have hrewrite :
      gaussianExpectationC n ρ (fun x y => (x i : ℂ) * conj (y j : ℂ)) =
        gaussianExpectationC n ρ (fun x y => (x i : ℂ) * (y j : ℂ)) := by
    apply gaussianExpectationC_eq_of_pointwise
    intro x y
    simp
  rw [hrewrite]
  exact gaussianExpectationC_coord_mul_coord_eq_ite ρ hρ i j

lemma gaussianMeanC_coord_mul_conj_coord_eq_ite
    {n : ℕ} (i j : Fin n) :
    gaussianMeanC n (fun x => (x i : ℂ) * conj (x j : ℂ)) =
      ((if i = j then 1 else 0 : ℝ) : ℂ) := by
  by_cases hij : i = j
  · subst hij
    rw [show gaussianMeanC n (fun x => (x i : ℂ) * conj (x i : ℂ)) =
        gaussianMeanC n (fun x => (x i : ℂ) * x i) by
          apply gaussianMeanC_eq_of_pointwise
          intro x
          simp]
    rw [gaussianMeanC_coord_mul_self_eq_one]
    simp
  · rw [show gaussianMeanC n (fun x => (x i : ℂ) * conj (x j : ℂ)) =
        gaussianMeanC n (fun x => (x i : ℂ) * x j) by
          apply gaussianMeanC_eq_of_pointwise
          intro x
          simp]
    rw [gaussianMeanC_mul_coords_eq_zero hij]
    simp [hij]

lemma integrable_coord_mul_conj_coord_complex
    {n : ℕ} (i j : Fin n) :
    Integrable (fun x : Fin n → ℝ => (x i : ℂ) * conj (x j : ℂ))
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
  refine (integrable_coord_mul_coords_complex i j).congr ?_
  filter_upwards with x
  simp

lemma gaussianMeanC_coordLinear_mul_conj_coordLinear
    {n : ℕ} (a b : Fin n → ℂ) :
    gaussianMeanC n
      (fun x =>
        (∑ i : Fin n, a i * (x i : ℂ)) *
          conj (∑ j : Fin n, b j * (x j : ℂ)))
      =
    ∑ i : Fin n, a i * conj (b i) := by
  have hexpand :
      gaussianMeanC n
        (fun x =>
          (∑ i : Fin n, a i * (x i : ℂ)) *
            conj (∑ j : Fin n, b j * (x j : ℂ)))
        =
      gaussianMeanC n
        (fun x =>
          ∑ i : Fin n, ∑ j : Fin n,
            (a i * conj (b j)) * ((x i : ℂ) * conj (x j : ℂ))) := by
    apply gaussianMeanC_eq_of_pointwise
    intro x
    simp [Finset.sum_mul_sum, mul_assoc, mul_left_comm, mul_comm]
  rw [hexpand]
  unfold gaussianMeanC
  rw [MeasureTheory.integral_finsetSum]
  · calc
      ∑ i : Fin n,
        ∫ x : Fin n → ℝ,
          (∑ j : Fin n,
            (a i * conj (b j)) * ((x i : ℂ) * conj (x j : ℂ)))
          ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)
        =
      ∑ i : Fin n, ∑ j : Fin n,
        (a i * conj (b j)) * ((if i = j then 1 else 0 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [MeasureTheory.integral_finsetSum]
          · refine Finset.sum_congr rfl ?_
            intro j hj
            have hcoord := gaussianMeanC_coord_mul_conj_coord_eq_ite (n := n) i j
            have hterm :
                gaussianMeanC n
                  (fun x => (a i * conj (b j)) * ((x i : ℂ) * conj (x j : ℂ))) =
                (a i * conj (b j)) * ((if i = j then 1 else 0 : ℝ) : ℂ) := by
              rw [gaussianMeanC_const_mul]
              rw [hcoord]
            simpa [gaussianMeanC, mul_assoc, mul_left_comm, mul_comm] using hterm
          · intro j hj
            exact (integrable_coord_mul_conj_coord_complex i j).const_mul (a i * conj (b j))
      _ = ∑ i : Fin n, a i * conj (b i) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [Finset.sum_eq_single i]
        · simp
        · intro j hj hji
          simp [Ne.symm hji]
        · intro hi_not_mem
          exact (hi_not_mem (Finset.mem_univ i)).elim
  · intro i hi
    exact MeasureTheory.integrable_finsetSum Finset.univ fun j hj =>
      (integrable_coord_mul_conj_coord_complex i j).const_mul (a i * conj (b j))

lemma gaussianExpectationC_coordLinear_mul_conj_coordLinear
    {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (a b : Fin n → ℂ) :
    gaussianExpectationC n ρ
      (fun x y =>
        (∑ i : Fin n, a i * (x i : ℂ)) *
          conj (∑ j : Fin n, b j * (y j : ℂ)))
      =
    ∑ i : Fin n, a i * conj (b i) * (ρ : ℂ) := by
  have hexpand :
      gaussianExpectationC n ρ
        (fun x y =>
          (∑ i : Fin n, a i * (x i : ℂ)) *
            conj (∑ j : Fin n, b j * (y j : ℂ)))
        =
      gaussianExpectationC n ρ
        (fun x y =>
          ∑ i : Fin n, ∑ j : Fin n,
            (a i * conj (b j)) * ((x i : ℂ) * conj (y j : ℂ))) := by
    apply gaussianExpectationC_eq_of_pointwise
    intro x y
    simp [Finset.sum_mul_sum, mul_assoc, mul_left_comm, mul_comm]
  rw [hexpand]
  unfold gaussianExpectationC
  rw [MeasureTheory.integral_finsetSum]
  · calc
      ∑ i : Fin n,
        ∫ xy : Fin n → ℝ × ℝ,
          (∑ j : Fin n,
            (a i * conj (b j)) *
              (((fun k => (xy k).1) i : ℂ) * conj (((fun k => (xy k).2) j : ℂ))))
          ∂Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
        =
      ∑ i : Fin n, ∑ j : Fin n,
        (a i * conj (b j)) * ((if i = j then ρ else 0 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [MeasureTheory.integral_finsetSum]
          · refine Finset.sum_congr rfl ?_
            intro j hj
            have hcoord :=
              gaussianExpectationC_coord_mul_conj_coord_eq_ite
                (n := n) ρ hρ i j
            have hterm :
                gaussianExpectationC n ρ
                  (fun x y =>
                    (a i * conj (b j)) * ((x i : ℂ) * conj (y j : ℂ))) =
                (a i * conj (b j)) * ((if i = j then ρ else 0 : ℝ) : ℂ) := by
              rw [gaussianExpectationC_const_mul]
              rw [hcoord]
            simpa [gaussianExpectationC, mul_assoc, mul_left_comm, mul_comm] using hterm
          · intro j hj
            exact
              (integrable_bivariate_coord_mul_conj_coord_complex
                (n := n) ρ hρ i j).const_mul (a i * conj (b j))
      _ = ∑ i : Fin n, a i * conj (b i) * (ρ : ℂ) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        calc
          ∑ j : Fin n, (a i * conj (b j)) * ((if i = j then ρ else 0 : ℝ) : ℂ)
              = (a i * conj (b i)) * (ρ : ℂ) := by
                rw [Finset.sum_eq_single i]
                · simp
                · intro j hj hji
                  simp [Ne.symm hji]
                · intro hi_not_mem
                  exact (hi_not_mem (Finset.mem_univ i)).elim
          _ = a i * conj (b i) * (ρ : ℂ) := by ring
  · intro i hi
    exact MeasureTheory.integrable_finsetSum Finset.univ fun j hj =>
      (integrable_bivariate_coord_mul_conj_coord_complex
        (n := n) ρ hρ i j).const_mul (a i * conj (b j))

lemma finset_sum_two_coord_linear
    {n : ℕ} {reIdx imIdx : Fin n} (hidx : reIdx ≠ imIdx)
    (a b : ℂ) (x : Fin n → ℝ) :
    (∑ k : Fin n, (if k = reIdx then a else if k = imIdx then b else 0) * (x k : ℂ)) =
      a * (x reIdx : ℂ) + b * (x imIdx : ℂ) := by
  classical
  rw [show
      (∑ k : Fin n, (if k = reIdx then a else if k = imIdx then b else 0) * (x k : ℂ)) =
        (∑ k : Fin n, if k = reIdx then a * (x k : ℂ) else 0) +
          (∑ k : Fin n, if k = imIdx then b * (x k : ℂ) else 0) by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k hk
    by_cases hre : k = reIdx
    · simp [hre, hidx]
    · simp [hre]]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

lemma exists_coordLinear_longCodePaperRealGaussianFactor_of_ne_zero
    {q R : ℕ} [NeZero q]
    {β : LongCodePoint q R} {j : Fin R}
    (hβ : β j ≠ 0) :
    ∃ a : Fin (longCodePaperRealGaussianDim q R) → ℂ,
      ∀ y : Fin (longCodePaperRealGaussianDim q R) → ℝ,
        longCodePaperRealGaussianFactor (q := q) (R := R) β j y =
          ∑ k : Fin (longCodePaperRealGaussianDim q R), a k * (y k : ℂ) := by
  classical
  by_cases hself :
      (longCodePaperRealRep (q := q) hβ).1 = -(longCodePaperRealRep (q := q) hβ).1
  · let reIdx : Fin (longCodePaperRealGaussianDim q R) :=
      (longCodePaperRealGaussianEquiv q R)
        (j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hβ))
    refine ⟨fun k => if k = reIdx then 1 else 0, ?_⟩
    intro y
    rw [longCodePaperRealGaussianFactor_eq_re_of_self (q := q) (R := R) hβ hself y]
    symm
    calc
      (∑ k : Fin (longCodePaperRealGaussianDim q R),
          (fun k => if k = reIdx then 1 else 0) k * (y k : ℂ)) =
        ∑ k : Fin (longCodePaperRealGaussianDim q R),
          if k = reIdx then (y k : ℂ) else 0 := by
            refine Finset.sum_congr rfl ?_
            intro k hk
            by_cases hkidx : k = reIdx <;> simp [hkidx]
      _ = (y reIdx : ℂ) := by
        rw [Finset.sum_ite_eq']
        simp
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
    · let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
      refine ⟨fun k => if k = reIdx then c else if k = imIdx then c * Complex.I else 0, ?_⟩
      intro y
      rw [longCodePaperRealGaussianFactor_eq_add_of_eq_rep
        (q := q) (R := R) hβ hself hrep y]
      calc
        ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            ((y reIdx : ℂ) + Complex.I * (y imIdx : ℂ))
            =
          c * (y reIdx : ℂ) + (c * Complex.I) * (y imIdx : ℂ) := by
            simp [c]
            ring
        _ =
          ∑ k : Fin (longCodePaperRealGaussianDim q R),
            (if k = reIdx then c else if k = imIdx then c * Complex.I else 0) * (y k : ℂ) := by
            exact (finset_sum_two_coord_linear (n := longCodePaperRealGaussianDim q R)
              hidx c (c * Complex.I) y).symm
    · let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
      refine ⟨fun k => if k = reIdx then c else if k = imIdx then -c * Complex.I else 0, ?_⟩
      intro y
      rw [longCodePaperRealGaussianFactor_eq_sub_of_ne_rep
        (q := q) (R := R) hβ hself hrep y]
      calc
        ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            ((y reIdx : ℂ) - Complex.I * (y imIdx : ℂ))
            =
          c * (y reIdx : ℂ) + (-c * Complex.I) * (y imIdx : ℂ) := by
            simp [c]
            ring
        _ =
          ∑ k : Fin (longCodePaperRealGaussianDim q R),
            (if k = reIdx then c else if k = imIdx then -c * Complex.I else 0) * (y k : ℂ) := by
            exact (finset_sum_two_coord_linear (n := longCodePaperRealGaussianDim q R)
              hidx c (-c * Complex.I) y).symm

lemma gaussianExpectationC_twoCoord_add_mul_conj_self_eq
    {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) {reIdx imIdx : Fin n}
    (hidx : reIdx ≠ imIdx) :
    gaussianExpectationC n ρ
      (fun x y =>
        (((1 / Real.sqrt 2 : ℝ) : ℂ) *
            ((x reIdx : ℂ) + Complex.I * (x imIdx : ℂ))) *
          conj
            (((1 / Real.sqrt 2 : ℝ) : ℂ) *
              ((y reIdx : ℂ) + Complex.I * (y imIdx : ℂ)))) =
      (ρ : ℂ) := by
  classical
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let a : Fin n → ℂ := fun k => if k = reIdx then c else if k = imIdx then c * Complex.I else 0
  have hlin : ∀ x : Fin n → ℝ,
      (∑ k : Fin n, a k * (x k : ℂ)) =
        c * ((x reIdx : ℂ) + Complex.I * (x imIdx : ℂ)) := by
    intro x
    calc
      (∑ k : Fin n, a k * (x k : ℂ)) =
          c * (x reIdx : ℂ) + (c * Complex.I) * (x imIdx : ℂ) := by
            simpa [a] using
              finset_sum_two_coord_linear (n := n) hidx c (c * Complex.I) x
      _ = c * ((x reIdx : ℂ) + Complex.I * (x imIdx : ℂ)) := by ring
  have hrew :
      gaussianExpectationC n ρ
        (fun x y =>
          (((1 / Real.sqrt 2 : ℝ) : ℂ) *
              ((x reIdx : ℂ) + Complex.I * (x imIdx : ℂ))) *
            conj
              (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                ((y reIdx : ℂ) + Complex.I * (y imIdx : ℂ)))) =
      gaussianExpectationC n ρ
        (fun x y =>
          (∑ k : Fin n, a k * (x k : ℂ)) *
            conj (∑ k : Fin n, a k * (y k : ℂ))) := by
    apply gaussianExpectationC_eq_of_pointwise
    intro x y
    rw [hlin x, hlin y]
  rw [hrew]
  rw [gaussianExpectationC_coordLinear_mul_conj_coordLinear (ρ := ρ) (hρ := hρ) (a := a) (b := a)]
  have hsum :
      (∑ k : Fin n, a k * conj (a k) * (ρ : ℂ)) =
        c * conj c * (ρ : ℂ) + (c * Complex.I) * conj (c * Complex.I) * (ρ : ℂ) := by
    rw [show
        (∑ k : Fin n, a k * conj (a k) * (ρ : ℂ)) =
          ∑ k : Fin n,
            if k = reIdx then c * conj c * (ρ : ℂ) else
              if k = imIdx then (c * Complex.I) * conj (c * Complex.I) * (ρ : ℂ) else 0 by
      refine Finset.sum_congr rfl ?_
      intro k hk
      by_cases hre : k = reIdx
      · simp [a, hre]
      · by_cases him : k = imIdx
        · subst him
          simp [a, hre]
        · simp [a, hre, him]]
    rw [show
        (∑ k : Fin n,
          if k = reIdx then c * conj c * (ρ : ℂ) else
            if k = imIdx then (c * Complex.I) * conj (c * Complex.I) * (ρ : ℂ) else 0) =
          (∑ k : Fin n, if k = reIdx then c * conj c * (ρ : ℂ) else 0) +
            (∑ k : Fin n, if k = imIdx then (c * Complex.I) * conj (c * Complex.I) * (ρ : ℂ) else 0) by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro k hk
      by_cases hre : k = reIdx
      · simp [hre, hidx]
      · simp [hre]]
    rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
  rw [hsum]
  simp [c]
  have hsqrt_sq : (Real.sqrt 2 : ℝ) ^ 2 = 2 := by
    rw [Real.sq_sqrt]
    positivity
  field_simp [hsqrt_sq]
  rw [pow_two, Complex.I_mul_I]
  norm_num
  have hsqrt_sq_c : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
    exact_mod_cast hsqrt_sq
  rw [hsqrt_sq_c]
  ring

lemma gaussianExpectationC_twoCoord_sub_mul_conj_self_eq
    {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) {reIdx imIdx : Fin n}
    (hidx : reIdx ≠ imIdx) :
    gaussianExpectationC n ρ
      (fun x y =>
        (((1 / Real.sqrt 2 : ℝ) : ℂ) *
            ((x reIdx : ℂ) - Complex.I * (x imIdx : ℂ))) *
          conj
            (((1 / Real.sqrt 2 : ℝ) : ℂ) *
              ((y reIdx : ℂ) - Complex.I * (y imIdx : ℂ)))) =
      (ρ : ℂ) := by
  classical
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let a : Fin n → ℂ := fun k => if k = reIdx then c else if k = imIdx then -c * Complex.I else 0
  have hlin : ∀ x : Fin n → ℝ,
      (∑ k : Fin n, a k * (x k : ℂ)) =
        c * ((x reIdx : ℂ) - Complex.I * (x imIdx : ℂ)) := by
    intro x
    calc
      (∑ k : Fin n, a k * (x k : ℂ)) =
          c * (x reIdx : ℂ) + (-c * Complex.I) * (x imIdx : ℂ) := by
            simpa [a] using
              finset_sum_two_coord_linear (n := n) hidx c (-c * Complex.I) x
      _ = c * ((x reIdx : ℂ) - Complex.I * (x imIdx : ℂ)) := by ring
  have hrew :
      gaussianExpectationC n ρ
        (fun x y =>
          (((1 / Real.sqrt 2 : ℝ) : ℂ) *
              ((x reIdx : ℂ) - Complex.I * (x imIdx : ℂ))) *
            conj
              (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                ((y reIdx : ℂ) - Complex.I * (y imIdx : ℂ)))) =
      gaussianExpectationC n ρ
        (fun x y =>
          (∑ k : Fin n, a k * (x k : ℂ)) *
            conj (∑ k : Fin n, a k * (y k : ℂ))) := by
    apply gaussianExpectationC_eq_of_pointwise
    intro x y
    rw [hlin x, hlin y]
  rw [hrew]
  rw [gaussianExpectationC_coordLinear_mul_conj_coordLinear (ρ := ρ) (hρ := hρ) (a := a) (b := a)]
  have hsum :
      (∑ k : Fin n, a k * conj (a k) * (ρ : ℂ)) =
        c * conj c * (ρ : ℂ) + (-c * Complex.I) * conj (-c * Complex.I) * (ρ : ℂ) := by
    rw [show
        (∑ k : Fin n, a k * conj (a k) * (ρ : ℂ)) =
          ∑ k : Fin n,
            if k = reIdx then c * conj c * (ρ : ℂ) else
              if k = imIdx then (-c * Complex.I) * conj (-c * Complex.I) * (ρ : ℂ) else 0 by
      refine Finset.sum_congr rfl ?_
      intro k hk
      by_cases hre : k = reIdx
      · simp [a, hre]
      · by_cases him : k = imIdx
        · subst him
          simp [a, hre]
        · simp [a, hre, him]]
    rw [show
        (∑ k : Fin n,
          if k = reIdx then c * conj c * (ρ : ℂ) else
            if k = imIdx then (-c * Complex.I) * conj (-c * Complex.I) * (ρ : ℂ) else 0) =
          (∑ k : Fin n, if k = reIdx then c * conj c * (ρ : ℂ) else 0) +
            (∑ k : Fin n, if k = imIdx then (-c * Complex.I) * conj (-c * Complex.I) * (ρ : ℂ) else 0) by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro k hk
      by_cases hre : k = reIdx
      · simp [hre, hidx]
      · simp [hre]]
    rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
  rw [hsum]
  simp [c]
  have hsqrt_sq : (Real.sqrt 2 : ℝ) ^ 2 = 2 := by
    rw [Real.sq_sqrt]
    positivity
  field_simp [hsqrt_sq]
  rw [pow_two, Complex.I_mul_I]
  norm_num
  have hsqrt_sq_c : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
    exact_mod_cast hsqrt_sq
  rw [hsqrt_sq_c]
  ring

lemma gaussianExpectationC_longCodePaperRealGaussianFactor_mul_conj_self_eq_weight
    {q R : ℕ} [NeZero q]
    (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (β : LongCodePoint q R) (j : Fin R) :
    gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
      (fun x y =>
        longCodePaperRealGaussianFactor (q := q) (R := R) β j x *
          conj (longCodePaperRealGaussianFactor (q := q) (R := R) β j y)) =
      if β j = 0 then (1 : ℂ) else (ρ : ℂ) := by
  classical
  by_cases hβ : β j = 0
  · have hrewrite :
        gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
          (fun x y =>
            longCodePaperRealGaussianFactor (q := q) (R := R) β j x *
              conj (longCodePaperRealGaussianFactor (q := q) (R := R) β j y)) =
        gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ (fun _ _ => (1 : ℂ)) := by
      apply gaussianExpectationC_eq_of_pointwise
      intro x y
      rw [longCodePaperRealGaussianFactor_eq_one_of_zero (q := q) (R := R) hβ x]
      rw [longCodePaperRealGaussianFactor_eq_one_of_zero (q := q) (R := R) hβ y]
      simp
    rw [hrewrite, gaussianExpectationC_const]
    simp [hβ]
  · by_cases hself :
        (longCodePaperRealRep (q := q) hβ).1 = -(longCodePaperRealRep (q := q) hβ).1
    · let reIdx : Fin (longCodePaperRealGaussianDim q R) :=
        (longCodePaperRealGaussianEquiv q R)
          (j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hβ))
      have hrewrite :
          gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
            (fun x y =>
              longCodePaperRealGaussianFactor (q := q) (R := R) β j x *
                conj (longCodePaperRealGaussianFactor (q := q) (R := R) β j y)) =
          gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
            (fun x y => (x reIdx : ℂ) * conj (y reIdx : ℂ)) := by
        apply gaussianExpectationC_eq_of_pointwise
        intro x y
        rw [longCodePaperRealGaussianFactor_eq_re_of_self (q := q) (R := R) hβ hself x]
        rw [longCodePaperRealGaussianFactor_eq_re_of_self (q := q) (R := R) hβ hself y]
      rw [hrewrite]
      rw [gaussianExpectationC_coord_mul_conj_coord_eq_ite
        (n := longCodePaperRealGaussianDim q R) ρ hρ reIdx reIdx]
      simp [hβ]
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
            gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
              (fun x y =>
                longCodePaperRealGaussianFactor (q := q) (R := R) β j x *
                  conj (longCodePaperRealGaussianFactor (q := q) (R := R) β j y)) =
            gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
              (fun x y =>
                (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                    ((x reIdx : ℂ) + Complex.I * (x imIdx : ℂ))) *
                  conj
                    (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                      ((y reIdx : ℂ) + Complex.I * (y imIdx : ℂ)))) := by
          apply gaussianExpectationC_eq_of_pointwise
          intro x y
          rw [longCodePaperRealGaussianFactor_eq_add_of_eq_rep
            (q := q) (R := R) hβ hself hrep x]
          rw [longCodePaperRealGaussianFactor_eq_add_of_eq_rep
            (q := q) (R := R) hβ hself hrep y]
        rw [hrewrite]
        rw [gaussianExpectationC_twoCoord_add_mul_conj_self_eq (ρ := ρ) (hρ := hρ) (hidx := hidx)]
        simp [hβ]
      · have hrewrite :
            gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
              (fun x y =>
                longCodePaperRealGaussianFactor (q := q) (R := R) β j x *
                  conj (longCodePaperRealGaussianFactor (q := q) (R := R) β j y)) =
            gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
              (fun x y =>
                (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                    ((x reIdx : ℂ) - Complex.I * (x imIdx : ℂ))) *
                  conj
                    (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                      ((y reIdx : ℂ) - Complex.I * (y imIdx : ℂ)))) := by
          apply gaussianExpectationC_eq_of_pointwise
          intro x y
          rw [longCodePaperRealGaussianFactor_eq_sub_of_ne_rep
            (q := q) (R := R) hβ hself hrep x]
          rw [longCodePaperRealGaussianFactor_eq_sub_of_ne_rep
            (q := q) (R := R) hβ hself hrep y]
        rw [hrewrite]
        rw [gaussianExpectationC_twoCoord_sub_mul_conj_self_eq (ρ := ρ) (hρ := hρ) (hidx := hidx)]
        simp [hβ]

lemma gaussianExpectationC_longCodePaperRealGaussianFactor_mul_conj_eq_mul_gaussianMeanC_of_ne_zero
    {q R : ℕ} [NeZero q]
    (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    {β β' : LongCodePoint q R} {j : Fin R}
    (hβ : β j ≠ 0) (hβ' : β' j ≠ 0) :
    gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
      (fun x y =>
        longCodePaperRealGaussianFactor (q := q) (R := R) β j x *
          conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)) =
      (ρ : ℂ) *
        gaussianMeanC (longCodePaperRealGaussianDim q R)
          (fun z =>
            longCodePaperRealGaussianFactor (q := q) (R := R) β j z *
              conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j z)) := by
  classical
  rcases exists_coordLinear_longCodePaperRealGaussianFactor_of_ne_zero
    (q := q) (R := R) (β := β) (j := j) hβ with ⟨a, ha⟩
  rcases exists_coordLinear_longCodePaperRealGaussianFactor_of_ne_zero
    (q := q) (R := R) (β := β') (j := j) hβ' with ⟨b, hb⟩
  have hcorr_rewrite :
      gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
        (fun x y =>
          longCodePaperRealGaussianFactor (q := q) (R := R) β j x *
            conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)) =
      gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
        (fun x y =>
          (∑ k : Fin (longCodePaperRealGaussianDim q R), a k * (x k : ℂ)) *
            conj (∑ k : Fin (longCodePaperRealGaussianDim q R), b k * (y k : ℂ))) := by
    apply gaussianExpectationC_eq_of_pointwise
    intro x y
    rw [ha x, hb y]
  have hmean_rewrite :
      gaussianMeanC (longCodePaperRealGaussianDim q R)
        (fun z =>
          longCodePaperRealGaussianFactor (q := q) (R := R) β j z *
            conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j z)) =
      gaussianMeanC (longCodePaperRealGaussianDim q R)
        (fun z =>
          (∑ k : Fin (longCodePaperRealGaussianDim q R), a k * (z k : ℂ)) *
            conj (∑ k : Fin (longCodePaperRealGaussianDim q R), b k * (z k : ℂ))) := by
    apply gaussianMeanC_eq_of_pointwise
    intro z
    rw [ha z, hb z]
  rw [hcorr_rewrite, hmean_rewrite]
  rw [gaussianExpectationC_coordLinear_mul_conj_coordLinear (ρ := ρ) (hρ := hρ)]
  rw [gaussianMeanC_coordLinear_mul_conj_coordLinear]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  ring

lemma gaussianExpectationC_longCodePaperRealGaussianFactor_mul_conj_eq_ite
    {q R : ℕ} [NeZero q]
    (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (β β' : LongCodePoint q R) (j : Fin R) :
    gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
      (fun x y =>
        longCodePaperRealGaussianFactor (q := q) (R := R) β j x *
          conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)) =
      if β j = β' j then
        if β j = 0 then (1 : ℂ) else (ρ : ℂ)
      else
        0 := by
  classical
  by_cases heq : β j = β' j
  · have hrewrite :
        gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
          (fun x y =>
            longCodePaperRealGaussianFactor (q := q) (R := R) β j x *
              conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)) =
        gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
          (fun x y =>
            longCodePaperRealGaussianFactor (q := q) (R := R) β j x *
              conj (longCodePaperRealGaussianFactor (q := q) (R := R) β j y)) := by
      apply gaussianExpectationC_eq_of_pointwise
      intro x y
      simp [longCodePaperRealGaussianFactor, heq]
    rw [hrewrite]
    rw [gaussianExpectationC_longCodePaperRealGaussianFactor_mul_conj_self_eq_weight
      (ρ := ρ) (hρ := hρ) (β := β) (j := j)]
    simp [heq]
  · by_cases hβ : β j = 0
    · by_cases hβ' : β' j = 0
      · exact (heq (by simp [hβ, hβ'])).elim
      · have hrewrite :
            gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
              (fun x y =>
                longCodePaperRealGaussianFactor (q := q) (R := R) β j x *
                  conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)) =
            gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
              (fun _x y => conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)) := by
          apply gaussianExpectationC_eq_of_pointwise
          intro x y
          rw [longCodePaperRealGaussianFactor_eq_one_of_zero (q := q) (R := R) hβ x]
          simp
        have hright :
            gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
              (fun _x y => conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)) =
            gaussianMeanC (longCodePaperRealGaussianDim q R)
              (fun y => conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)) := by
          exact gaussianExpectationC_right_eq_gaussianMeanC (ρ := ρ) (hρ := hρ)
            (F := fun y => conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j y))
            ((continuous_star.measurable.comp
              (measurable_longCodePaperRealGaussianFactor (q := q) (R := R) β' j)).aestronglyMeasurable)
        rw [hrewrite, hright]
        rw [gaussianMeanC_conj]
        have hz :=
          gaussianMeanC_longCodePaperRealGaussianFactor_eq_zero_of_ne_zero
            (q := q) (R := R) (β := β') (j := j) hβ'
        simp [hz, heq]
    · by_cases hβ' : β' j = 0
      · have hrewrite :
            gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
              (fun x y =>
                longCodePaperRealGaussianFactor (q := q) (R := R) β j x *
                  conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)) =
            gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
              (fun x _y => longCodePaperRealGaussianFactor (q := q) (R := R) β j x) := by
          apply gaussianExpectationC_eq_of_pointwise
          intro x y
          rw [longCodePaperRealGaussianFactor_eq_one_of_zero (q := q) (R := R) hβ' y]
          simp
        have hleft :
            gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
              (fun x _y => longCodePaperRealGaussianFactor (q := q) (R := R) β j x) =
            gaussianMeanC (longCodePaperRealGaussianDim q R)
              (fun x => longCodePaperRealGaussianFactor (q := q) (R := R) β j x) := by
          exact gaussianExpectationC_left_eq_gaussianMeanC (ρ := ρ)
            (F := fun x => longCodePaperRealGaussianFactor (q := q) (R := R) β j x)
            ((measurable_longCodePaperRealGaussianFactor (q := q) (R := R) β j).aestronglyMeasurable)
        rw [hrewrite, hleft]
        have hz :=
          gaussianMeanC_longCodePaperRealGaussianFactor_eq_zero_of_ne_zero
            (q := q) (R := R) (β := β) (j := j) hβ
        simp [hz, heq]
      · rw [
          gaussianExpectationC_longCodePaperRealGaussianFactor_mul_conj_eq_mul_gaussianMeanC_of_ne_zero
            (ρ := ρ) (hρ := hρ) (β := β) (β' := β') (j := j) hβ hβ']
        rw [gaussianMeanC_longCodePaperRealGaussianFactor_mul_conj_eq_ite
          (q := q) (R := R) β β' j]
        simp [heq]

noncomputable def longCodePaperRealSplitPairMeasurableEquiv
    {q R : ℕ} [NeZero q] (k : Fin R) :
    ((LongCodePaperRealCoord q → ℝ × ℝ) ×
        (longCodePaperRealInactiveIndex q R k → ℝ × ℝ)) ≃ᵐ
      (Fin (longCodePaperRealGaussianDim q R) → ℝ × ℝ) := by
  let ι := longCodePaperRealGaussianIndex q R
  let p : ι → Prop := fun s => s.1 = k
  let eActive : (LongCodePaperRealCoord q → ℝ × ℝ) ≃ᵐ ({s : ι // p s} → ℝ × ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : {s : ι // p s} => ℝ × ℝ)
      (longCodePaperRealActiveSubtypeEquiv (q := q) (R := R) k).symm
  let eSplit : (ι → ℝ × ℝ) ≃ᵐ
      (({s : ι // p s} → ℝ × ℝ) × (longCodePaperRealInactiveIndex q R k → ℝ × ℝ)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ × ℝ) p
  let eFull : (ι → ℝ × ℝ) ≃ᵐ (Fin (longCodePaperRealGaussianDim q R) → ℝ × ℝ) :=
    MeasurableEquiv.piCongrLeft
      (fun _ : Fin (longCodePaperRealGaussianDim q R) => ℝ × ℝ)
      (longCodePaperRealGaussianEquiv q R)
  exact (eActive.prodCongr (MeasurableEquiv.refl _)).trans (eSplit.symm.trans eFull)

lemma longCodePaperRealSplitPairMeasurableEquiv_apply
    {q R : ℕ} [NeZero q] (k : Fin R)
    (za : LongCodePaperRealCoord q → ℝ × ℝ)
    (zr : longCodePaperRealInactiveIndex q R k → ℝ × ℝ) :
    longCodePaperRealSplitPairMeasurableEquiv (q := q) (R := R) k (za, zr)
      =
    fun i =>
      (longCodePaperRealSplitAssemble (q := q) (R := R) k
          (fun u => (za u).1) (fun s => (zr s).1) i,
        longCodePaperRealSplitAssemble (q := q) (R := R) k
          (fun u => (za u).2) (fun s => (zr s).2) i) := by
  let ι := longCodePaperRealGaussianIndex q R
  let p : ι → Prop := fun s => s.1 = k
  let eActive : (LongCodePaperRealCoord q → ℝ × ℝ) ≃ᵐ ({s : ι // p s} → ℝ × ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : {s : ι // p s} => ℝ × ℝ)
      (longCodePaperRealActiveSubtypeEquiv (q := q) (R := R) k).symm
  let eSplit : (ι → ℝ × ℝ) ≃ᵐ
      (({s : ι // p s} → ℝ × ℝ) × (longCodePaperRealInactiveIndex q R k → ℝ × ℝ)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ × ℝ) p
  let eFull : (ι → ℝ × ℝ) ≃ᵐ (Fin (longCodePaperRealGaussianDim q R) → ℝ × ℝ) :=
    MeasurableEquiv.piCongrLeft
      (fun _ : Fin (longCodePaperRealGaussianDim q R) => ℝ × ℝ)
      (longCodePaperRealGaussianEquiv q R)
  have hActive :
      eActive za = fun s => za ((longCodePaperRealActiveSubtypeEquiv (q := q) (R := R) k) s) := by
    funext s
    simp [eActive, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  funext i
  change eFull (eSplit.symm (eActive za, zr)) i = _
  rw [hActive]
  by_cases hi : ((longCodePaperRealGaussianEquiv q R).symm i).1 = k
  · simp [eFull, eSplit, longCodePaperRealSplitAssemble, longCodePaperRealSplitAssembleIndex,
      MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast,
      longCodePaperRealActiveSubtypeEquiv, p, hi]
  · simp [eFull, eSplit, longCodePaperRealSplitAssemble, longCodePaperRealSplitAssembleIndex,
      MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast,
      longCodePaperRealActiveSubtypeEquiv, p, hi]

lemma longCodePaperRealSplitPairMeasurableEquiv_measurePreserving
    {q R : ℕ} [NeZero q] (k : Fin R) (ρ : ℝ) :
    MeasurePreserving
      (longCodePaperRealSplitPairMeasurableEquiv (q := q) (R := R) k)
      ((Measure.pi (fun _ : LongCodePaperRealCoord q => bivariateGaussian ρ)).prod
        (Measure.pi (fun _ : longCodePaperRealInactiveIndex q R k => bivariateGaussian ρ)))
      (Measure.pi (fun _ : Fin (longCodePaperRealGaussianDim q R) => bivariateGaussian ρ)) := by
  let ι := longCodePaperRealGaussianIndex q R
  let p : ι → Prop := fun s => s.1 = k
  let eActive : (LongCodePaperRealCoord q → ℝ × ℝ) ≃ᵐ ({s : ι // p s} → ℝ × ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : {s : ι // p s} => ℝ × ℝ)
      (longCodePaperRealActiveSubtypeEquiv (q := q) (R := R) k).symm
  let eSplit : (ι → ℝ × ℝ) ≃ᵐ
      (({s : ι // p s} → ℝ × ℝ) × (longCodePaperRealInactiveIndex q R k → ℝ × ℝ)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ × ℝ) p
  let eFull : (ι → ℝ × ℝ) ≃ᵐ (Fin (longCodePaperRealGaussianDim q R) → ℝ × ℝ) :=
    MeasurableEquiv.piCongrLeft
      (fun _ : Fin (longCodePaperRealGaussianDim q R) => ℝ × ℝ)
      (longCodePaperRealGaussianEquiv q R)
  have hA :
      MeasurePreserving eActive
        (Measure.pi (fun _ : LongCodePaperRealCoord q => bivariateGaussian ρ))
        (Measure.pi (fun _ : {s : ι // p s} => bivariateGaussian ρ)) := by
    simpa [eActive] using
      (MeasureTheory.measurePreserving_piCongrLeft
        (μ := fun _ : {s : ι // p s} => bivariateGaussian ρ)
        (longCodePaperRealActiveSubtypeEquiv (q := q) (R := R) k).symm)
  have hProd :=
    MeasurePreserving.prod hA
      (MeasurePreserving.id
        (Measure.pi (fun _ : longCodePaperRealInactiveIndex q R k => bivariateGaussian ρ)))
  have hSplit :
      MeasurePreserving eSplit.symm
        ((Measure.pi (fun _ : {s : ι // p s} => bivariateGaussian ρ)).prod
          (Measure.pi (fun _ : longCodePaperRealInactiveIndex q R k => bivariateGaussian ρ)))
        (Measure.pi (fun _ : ι => bivariateGaussian ρ)) := by
    simpa [eSplit, p] using
      (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
        (μ := fun _ : ι => bivariateGaussian ρ) p).symm
  have hFull :
      MeasurePreserving eFull
        (Measure.pi (fun _ : ι => bivariateGaussian ρ))
        (Measure.pi (fun _ : Fin (longCodePaperRealGaussianDim q R) => bivariateGaussian ρ)) := by
    simpa [eFull] using
      (MeasureTheory.measurePreserving_piCongrLeft
        (μ := fun _ : Fin (longCodePaperRealGaussianDim q R) => bivariateGaussian ρ)
        (longCodePaperRealGaussianEquiv q R))
  change MeasurePreserving
    (eFull ∘ eSplit.symm ∘
      (eActive.prodCongr
        (MeasurableEquiv.refl (longCodePaperRealInactiveIndex q R k → ℝ × ℝ))))
    ((Measure.pi (fun _ : LongCodePaperRealCoord q => bivariateGaussian ρ)).prod
      (Measure.pi (fun _ : longCodePaperRealInactiveIndex q R k => bivariateGaussian ρ)))
    (Measure.pi (fun _ : Fin (longCodePaperRealGaussianDim q R) => bivariateGaussian ρ))
  exact hFull.comp (hSplit.comp hProd)

lemma gaussianExpectationC_eq_split_zeroActive_of_update_invariant
    {q R : ℕ} [NeZero q]
    (ρ : ℝ) (k : Fin R)
    (A : (Fin (longCodePaperRealGaussianDim q R) → ℝ) →
      (Fin (longCodePaperRealGaussianDim q R) → ℝ) → ℂ)
    (hAx : ∀ x y : Fin (longCodePaperRealGaussianDim q R) → ℝ,
      ∀ u : LongCodePaperRealCoord q, ∀ t : ℝ,
        A (Function.update x ((longCodePaperRealGaussianEquiv q R) (k, u)) t) y = A x y)
    (hAy : ∀ x y : Fin (longCodePaperRealGaussianDim q R) → ℝ,
      ∀ u : LongCodePaperRealCoord q, ∀ t : ℝ,
        A x (Function.update y ((longCodePaperRealGaussianEquiv q R) (k, u)) t) = A x y) :
    gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ A =
      ∫ zr : longCodePaperRealInactiveIndex q R k → ℝ × ℝ,
        A
          (longCodePaperRealSplitAssemble (q := q) (R := R) k
            (fun _ => 0) (fun s => (zr s).1))
          (longCodePaperRealSplitAssemble (q := q) (R := R) k
            (fun _ => 0) (fun s => (zr s).2))
        ∂(Measure.pi (fun _ : longCodePaperRealInactiveIndex q R k => bivariateGaussian ρ)) := by
  let μa : Measure (LongCodePaperRealCoord q → ℝ × ℝ) :=
    Measure.pi (fun _ : LongCodePaperRealCoord q => bivariateGaussian ρ)
  let μr : Measure (longCodePaperRealInactiveIndex q R k → ℝ × ℝ) :=
    Measure.pi (fun _ : longCodePaperRealInactiveIndex q R k => bivariateGaussian ρ)
  let e := longCodePaperRealSplitPairMeasurableEquiv (q := q) (R := R) k
  have hmp := longCodePaperRealSplitPairMeasurableEquiv_measurePreserving
    (q := q) (R := R) k ρ
  calc
    gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ A
      =
        ∫ w : (LongCodePaperRealCoord q → ℝ × ℝ) ×
            (longCodePaperRealInactiveIndex q R k → ℝ × ℝ),
          A (fun i => (e w i).1) (fun i => (e w i).2) ∂(μa.prod μr) := by
            unfold gaussianExpectationC
            symm
            exact
              MeasureTheory.MeasurePreserving.integral_comp
                (h₁ := hmp) (h₂ := e.measurableEmbedding)
                (g := fun xy : Fin (longCodePaperRealGaussianDim q R) → ℝ × ℝ =>
                  A (fun i => (xy i).1) (fun i => (xy i).2))
    _ =
        ∫ w : (LongCodePaperRealCoord q → ℝ × ℝ) ×
            (longCodePaperRealInactiveIndex q R k → ℝ × ℝ),
          A
            (longCodePaperRealSplitAssemble (q := q) (R := R) k
              (fun _ => 0) (fun s => (w.2 s).1))
            (longCodePaperRealSplitAssemble (q := q) (R := R) k
              (fun _ => 0) (fun s => (w.2 s).2)) ∂(μa.prod μr) := by
              apply integral_congr_ae
              filter_upwards with w
              rcases w with ⟨za, zr⟩
              rw [longCodePaperRealSplitPairMeasurableEquiv_apply]
              simp only
              let xfull := longCodePaperRealSplitAssemble (q := q) (R := R) k
                (fun u => (za u).1) (fun s => (zr s).1)
              let yfull := longCodePaperRealSplitAssemble (q := q) (R := R) k
                (fun u => (za u).2) (fun s => (zr s).2)
              let xzero := longCodePaperRealSplitAssemble (q := q) (R := R) k
                (fun _ => 0) (fun s => (zr s).1)
              let yzero := longCodePaperRealSplitAssemble (q := q) (R := R) k
                (fun _ => 0) (fun s => (zr s).2)
              have hx : A xfull yfull = A xzero yfull := by
                let B : (LongCodePaperRealCoord q → ℝ) → ℂ := fun xa =>
                  A (longCodePaperRealSplitAssemble (q := q) (R := R) k xa (fun s => (zr s).1)) yfull
                have hB :
                    ∀ z : LongCodePaperRealCoord q → ℝ, ∀ u : LongCodePaperRealCoord q, ∀ t : ℝ,
                      B (Function.update z u t) = B z := by
                  intro z u t
                  dsimp [B]
                  rw [← longCodePaperRealSplitAssemble_update_active (q := q) (R := R) k z
                    (fun s => (zr s).1) u t]
                  exact hAx _ _ u t
                exact eq_of_update_invariant B hB (fun u => (za u).1) (fun _ => 0)
              have hy : A xzero yfull = A xzero yzero := by
                let B : (LongCodePaperRealCoord q → ℝ) → ℂ := fun ya =>
                  A xzero (longCodePaperRealSplitAssemble (q := q) (R := R) k ya (fun s => (zr s).2))
                have hB :
                    ∀ z : LongCodePaperRealCoord q → ℝ, ∀ u : LongCodePaperRealCoord q, ∀ t : ℝ,
                      B (Function.update z u t) = B z := by
                  intro z u t
                  dsimp [B]
                  rw [← longCodePaperRealSplitAssemble_update_active (q := q) (R := R) k z
                    (fun s => (zr s).2) u t]
                  exact hAy _ _ u t
                exact eq_of_update_invariant B hB (fun u => (za u).2) (fun _ => 0)
              exact hx.trans hy
    _ =
        ∫ zr : longCodePaperRealInactiveIndex q R k → ℝ × ℝ,
          A
            (longCodePaperRealSplitAssemble (q := q) (R := R) k
              (fun _ => 0) (fun s => (zr s).1))
            (longCodePaperRealSplitAssemble (q := q) (R := R) k
              (fun _ => 0) (fun s => (zr s).2)) ∂μr := by
              have hfst :=
                (MeasureTheory.integral_fun_snd
                  (μ := μa) (ν := μr)
                  (f := fun zr : longCodePaperRealInactiveIndex q R k → ℝ × ℝ =>
                    A
                      (longCodePaperRealSplitAssemble (q := q) (R := R) k
                        (fun _ => 0) (fun s => (zr s).1))
                      (longCodePaperRealSplitAssemble (q := q) (R := R) k
                        (fun _ => 0) (fun s => (zr s).2))))
              have hprob : μa.real Set.univ = 1 := by
                simp [μa]
              exact hfst.trans <| by
                rw [hprob]
                exact one_smul ℝ _
    _ =
        ∫ zr : longCodePaperRealInactiveIndex q R k → ℝ × ℝ,
          A
            (longCodePaperRealSplitAssemble (q := q) (R := R) k
              (fun _ => 0) (fun s => (zr s).1))
            (longCodePaperRealSplitAssemble (q := q) (R := R) k
              (fun _ => 0) (fun s => (zr s).2))
        ∂(Measure.pi (fun _ : longCodePaperRealInactiveIndex q R k => bivariateGaussian ρ)) := by
          simp [μr]

lemma integral_active_bivariate_longCodePaperRealGaussianFactor_mul_conj_eq_ite
    {q R : ℕ} [NeZero q]
    (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : Fin R) (β β' : LongCodePoint q R) :
    ∫ za : LongCodePaperRealCoord q → ℝ × ℝ,
        longCodePaperRealGaussianFactor (q := q) (R := R) β k
          (longCodePaperRealSplitAssemble (q := q) (R := R) k
            (fun u => (za u).1) (fun _ => 0)) *
          conj
            (longCodePaperRealGaussianFactor (q := q) (R := R) β' k
              (longCodePaperRealSplitAssemble (q := q) (R := R) k
                (fun u => (za u).2) (fun _ => 0)))
      ∂(Measure.pi (fun _ : LongCodePaperRealCoord q => bivariateGaussian ρ))
      =
    if β k = β' k then if β k = 0 then (1 : ℂ) else (ρ : ℂ) else 0 := by
  let eIndex : LongCodePaperRealCoord q ≃ Fin (longCodePaperRealGaussianDim q 1) :=
    (longCodePaperRealSingleIndexEquiv q).symm.trans (longCodePaperRealGaussianEquiv q 1)
  let em : (LongCodePaperRealCoord q → ℝ × ℝ) ≃ᵐ
      (Fin (longCodePaperRealGaussianDim q 1) → ℝ × ℝ) :=
    MeasurableEquiv.piCongrLeft
      (fun _ : Fin (longCodePaperRealGaussianDim q 1) => ℝ × ℝ) eIndex
  let μa : Measure (LongCodePaperRealCoord q → ℝ × ℝ) :=
    Measure.pi (fun _ : LongCodePaperRealCoord q => bivariateGaussian ρ)
  let μ1 : Measure (Fin (longCodePaperRealGaussianDim q 1) → ℝ × ℝ) :=
    Measure.pi (fun _ : Fin (longCodePaperRealGaussianDim q 1) => bivariateGaussian ρ)
  let F : (Fin (longCodePaperRealGaussianDim q 1) → ℝ × ℝ) → ℂ :=
    fun xy =>
      longCodePaperRealGaussianFactor (q := q) (R := 1) (fun _ => β k) 0
          (fun i => (xy i).1) *
        conj
          (longCodePaperRealGaussianFactor (q := q) (R := 1) (fun _ => β' k) 0
            (fun i => (xy i).2))
  have hmp : MeasurePreserving em μa μ1 := by
    simpa [μa, μ1, em, eIndex] using
      (MeasureTheory.measurePreserving_piCongrLeft
        (μ := fun _ : Fin (longCodePaperRealGaussianDim q 1) => bivariateGaussian ρ) eIndex)
  have hpoint :
      (fun za : LongCodePaperRealCoord q → ℝ × ℝ =>
        longCodePaperRealGaussianFactor (q := q) (R := R) β k
          (longCodePaperRealSplitAssemble (q := q) (R := R) k
            (fun u => (za u).1) (fun _ => 0)) *
          conj
            (longCodePaperRealGaussianFactor (q := q) (R := R) β' k
              (longCodePaperRealSplitAssemble (q := q) (R := R) k
                (fun u => (za u).2) (fun _ => 0))))
        = fun za => F (em za) := by
    funext za
    dsimp [F]
    let zx : longCodePaperRealGaussianIndex q 1 → ℝ :=
      fun s => (za ((longCodePaperRealSingleIndexEquiv q) s)).1
    let zy : longCodePaperRealGaussianIndex q 1 → ℝ :=
      fun s => (za ((longCodePaperRealSingleIndexEquiv q) s)).2
    rw [show
        longCodePaperRealGaussianFactor (q := q) (R := R) β k
            (longCodePaperRealSplitAssemble (q := q) (R := R) k
              (fun u => (za u).1) (fun _ => 0))
          =
        longCodePaperRealGaussianFactor (q := q) (R := 1) (fun _ => β k) 0
          (fun i => zx ((longCodePaperRealGaussianEquiv q 1).symm i)) by
            simpa [zx] using
              (longCodePaperRealGaussianFactor_splitAssemble_eq_single
                (q := q) (R := R) k β zx)]
    rw [show
        longCodePaperRealGaussianFactor (q := q) (R := R) β' k
            (longCodePaperRealSplitAssemble (q := q) (R := R) k
              (fun u => (za u).2) (fun _ => 0))
          =
        longCodePaperRealGaussianFactor (q := q) (R := 1) (fun _ => β' k) 0
          (fun i => zy ((longCodePaperRealGaussianEquiv q 1).symm i)) by
            simpa [zy] using
              (longCodePaperRealGaussianFactor_splitAssemble_eq_single
                (q := q) (R := R) k β' zy)]
    simp [em, eIndex, zx, zy, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rw [hpoint]
  have hI :
      ∫ za : LongCodePaperRealCoord q → ℝ × ℝ, F (em za) ∂μa =
        ∫ xy : Fin (longCodePaperRealGaussianDim q 1) → ℝ × ℝ, F xy ∂μ1 := by
    exact
      MeasureTheory.MeasurePreserving.integral_comp
        (h₁ := hmp) (h₂ := em.measurableEmbedding) (g := F)
  rw [hI]
  have hone :=
    gaussianExpectationC_longCodePaperRealGaussianFactor_mul_conj_eq_ite
      (q := q) (R := 1) ρ hρ (fun _ : Fin 1 => β k) (fun _ : Fin 1 => β' k) 0
  simpa [gaussianExpectationC, F, μ1] using hone

theorem gaussianExpectationC_mul_longCodePaperRealGaussianFactor_mul_conj_eq_weight_of_update_invariant
    {q R : ℕ} [NeZero q]
    (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : Fin R)
    (β β' : LongCodePoint q R)
    (A : (Fin (longCodePaperRealGaussianDim q R) → ℝ) →
      (Fin (longCodePaperRealGaussianDim q R) → ℝ) → ℂ)
    (hAx : ∀ x y : Fin (longCodePaperRealGaussianDim q R) → ℝ,
      ∀ u : LongCodePaperRealCoord q, ∀ t : ℝ,
        A (Function.update x ((longCodePaperRealGaussianEquiv q R) (k, u)) t) y = A x y)
    (hAy : ∀ x y : Fin (longCodePaperRealGaussianDim q R) → ℝ,
      ∀ u : LongCodePaperRealCoord q, ∀ t : ℝ,
        A x (Function.update y ((longCodePaperRealGaussianEquiv q R) (k, u)) t) = A x y)
    (hprod_int :
      Integrable
        (fun xy : Fin (longCodePaperRealGaussianDim q R) → ℝ × ℝ =>
          A (fun i => (xy i).1) (fun i => (xy i).2) *
            longCodePaperRealGaussianFactor (q := q) (R := R) β k (fun i => (xy i).1) *
            conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' k (fun i => (xy i).2)))
        (Measure.pi (fun _ : Fin (longCodePaperRealGaussianDim q R) => bivariateGaussian ρ))) :
    gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
      (fun x y =>
        A x y *
          longCodePaperRealGaussianFactor (q := q) (R := R) β k x *
          conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' k y)) =
      (if β k = β' k then if β k = 0 then (1 : ℂ) else (ρ : ℂ) else 0) *
        gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ A := by
  let μa : Measure (LongCodePaperRealCoord q → ℝ × ℝ) :=
    Measure.pi (fun _ : LongCodePaperRealCoord q => bivariateGaussian ρ)
  let μr : Measure (longCodePaperRealInactiveIndex q R k → ℝ × ℝ) :=
    Measure.pi (fun _ : longCodePaperRealInactiveIndex q R k => bivariateGaussian ρ)
  let e := longCodePaperRealSplitPairMeasurableEquiv (q := q) (R := R) k
  let weight : ℂ := if β k = β' k then if β k = 0 then (1 : ℂ) else (ρ : ℂ) else 0
  let G : (LongCodePaperRealCoord q → ℝ × ℝ) →
      (longCodePaperRealInactiveIndex q R k → ℝ × ℝ) → ℂ :=
    fun za zr =>
      let x := longCodePaperRealSplitAssemble (q := q) (R := R) k
        (fun u => (za u).1) (fun s => (zr s).1)
      let y := longCodePaperRealSplitAssemble (q := q) (R := R) k
        (fun u => (za u).2) (fun s => (zr s).2)
      A x y *
        longCodePaperRealGaussianFactor (q := q) (R := R) β k x *
        conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' k y)
  have hG_prod : Integrable (Function.uncurry G) (μa.prod μr) := by
    have hcomp :=
      (longCodePaperRealSplitPairMeasurableEquiv_measurePreserving
        (q := q) (R := R) k ρ).integrable_comp_of_integrable hprod_int
    refine hcomp.congr ?_
    filter_upwards with w
    rcases w with ⟨za, zr⟩
    simp [G, Function.comp, Function.uncurry, longCodePaperRealSplitPairMeasurableEquiv_apply]
  let H : (LongCodePaperRealCoord q → ℝ × ℝ) →
      (longCodePaperRealInactiveIndex q R k → ℝ × ℝ) → ℂ :=
    fun za zr =>
      let x0 := longCodePaperRealSplitAssemble (q := q) (R := R) k
        (fun _ => 0) (fun s => (zr s).1)
      let y0 := longCodePaperRealSplitAssemble (q := q) (R := R) k
        (fun _ => 0) (fun s => (zr s).2)
      let xa := longCodePaperRealSplitAssemble (q := q) (R := R) k
        (fun u => (za u).1) (fun _ => 0)
      let ya := longCodePaperRealSplitAssemble (q := q) (R := R) k
        (fun u => (za u).2) (fun _ => 0)
      A x0 y0 *
        (longCodePaperRealGaussianFactor (q := q) (R := R) β k xa *
          conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' k ya))
  have hGH : Function.uncurry G = Function.uncurry H := by
    funext w
    rcases w with ⟨za, zr⟩
    dsimp [G, H]
    let xfull := longCodePaperRealSplitAssemble (q := q) (R := R) k
      (fun u => (za u).1) (fun s => (zr s).1)
    let yfull := longCodePaperRealSplitAssemble (q := q) (R := R) k
      (fun u => (za u).2) (fun s => (zr s).2)
    let xzero := longCodePaperRealSplitAssemble (q := q) (R := R) k
      (fun _ => 0) (fun s => (zr s).1)
    let yzero := longCodePaperRealSplitAssemble (q := q) (R := R) k
      (fun _ => 0) (fun s => (zr s).2)
    have hx : A xfull yfull = A xzero yfull := by
      let B : (LongCodePaperRealCoord q → ℝ) → ℂ := fun xa =>
        A (longCodePaperRealSplitAssemble (q := q) (R := R) k xa (fun s => (zr s).1)) yfull
      have hB : ∀ z : LongCodePaperRealCoord q → ℝ, ∀ u : LongCodePaperRealCoord q, ∀ t : ℝ,
          B (Function.update z u t) = B z := by
        intro z u t
        dsimp [B]
        rw [← longCodePaperRealSplitAssemble_update_active (q := q) (R := R) k z
          (fun s => (zr s).1) u t]
        exact hAx _ _ u t
      exact eq_of_update_invariant B hB (fun u => (za u).1) (fun _ => 0)
    have hy : A xzero yfull = A xzero yzero := by
      let B : (LongCodePaperRealCoord q → ℝ) → ℂ := fun ya =>
        A xzero (longCodePaperRealSplitAssemble (q := q) (R := R) k ya (fun s => (zr s).2))
      have hB : ∀ z : LongCodePaperRealCoord q → ℝ, ∀ u : LongCodePaperRealCoord q, ∀ t : ℝ,
          B (Function.update z u t) = B z := by
        intro z u t
        dsimp [B]
        rw [← longCodePaperRealSplitAssemble_update_active (q := q) (R := R) k z
          (fun s => (zr s).2) u t]
        exact hAy _ _ u t
      exact eq_of_update_invariant B hB (fun u => (za u).2) (fun _ => 0)
    have hβ :
        longCodePaperRealGaussianFactor (q := q) (R := R) β k xfull =
          longCodePaperRealGaussianFactor (q := q) (R := R) β k
            (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun u => (za u).1) (fun _ => 0)) :=
      longCodePaperRealGaussianFactor_splitAssemble_eq_zeroInactive
        (q := q) (R := R) k β (fun u => (za u).1) (fun s => (zr s).1)
    have hβ' :
        longCodePaperRealGaussianFactor (q := q) (R := R) β' k yfull =
          longCodePaperRealGaussianFactor (q := q) (R := R) β' k
            (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun u => (za u).2) (fun _ => 0)) :=
      longCodePaperRealGaussianFactor_splitAssemble_eq_zeroInactive
        (q := q) (R := R) k β' (fun u => (za u).2) (fun s => (zr s).2)
    rw [hx, hy, hβ, hβ']
    ring
  have hH_prod : Integrable (Function.uncurry H) (μa.prod μr) := by
    rw [← hGH]
    exact hG_prod
  have hsplit :
      gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
        (fun x y =>
          A x y *
            longCodePaperRealGaussianFactor (q := q) (R := R) β k x *
            conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' k y)) =
      ∫ zr : longCodePaperRealInactiveIndex q R k → ℝ × ℝ,
          ∫ za : LongCodePaperRealCoord q → ℝ × ℝ, H za zr ∂μa ∂μr := by
    unfold gaussianExpectationC
    have hI :
        ∫ w : (LongCodePaperRealCoord q → ℝ × ℝ) ×
            (longCodePaperRealInactiveIndex q R k → ℝ × ℝ),
          (fun xy : Fin (longCodePaperRealGaussianDim q R) → ℝ × ℝ =>
              A (fun i => (xy i).1) (fun i => (xy i).2) *
                longCodePaperRealGaussianFactor (q := q) (R := R) β k (fun i => (xy i).1) *
                conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' k (fun i => (xy i).2))) (e w)
            ∂(μa.prod μr)
          =
        ∫ xy : Fin (longCodePaperRealGaussianDim q R) → ℝ × ℝ,
          A (fun i => (xy i).1) (fun i => (xy i).2) *
            longCodePaperRealGaussianFactor (q := q) (R := R) β k (fun i => (xy i).1) *
            conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' k (fun i => (xy i).2))
          ∂(Measure.pi (fun _ : Fin (longCodePaperRealGaussianDim q R) => bivariateGaussian ρ)) := by
          exact
            MeasureTheory.MeasurePreserving.integral_comp
              (h₁ := longCodePaperRealSplitPairMeasurableEquiv_measurePreserving
                (q := q) (R := R) k ρ)
              (h₂ := e.measurableEmbedding)
              (g := fun xy : Fin (longCodePaperRealGaussianDim q R) → ℝ × ℝ =>
                A (fun i => (xy i).1) (fun i => (xy i).2) *
                  longCodePaperRealGaussianFactor (q := q) (R := R) β k (fun i => (xy i).1) *
                  conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' k (fun i => (xy i).2)))
    have hcomp :
        (fun w : (LongCodePaperRealCoord q → ℝ × ℝ) ×
            (longCodePaperRealInactiveIndex q R k → ℝ × ℝ) =>
          (fun xy : Fin (longCodePaperRealGaussianDim q R) → ℝ × ℝ =>
              A (fun i => (xy i).1) (fun i => (xy i).2) *
                longCodePaperRealGaussianFactor (q := q) (R := R) β k (fun i => (xy i).1) *
                conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' k (fun i => (xy i).2))) (e w))
        = Function.uncurry G := by
      funext w
      rcases w with ⟨za, zr⟩
      rw [longCodePaperRealSplitPairMeasurableEquiv_apply]
      simp [G, Function.uncurry]
    calc
      ∫ xy : Fin (longCodePaperRealGaussianDim q R) → ℝ × ℝ,
          A (fun i => (xy i).1) (fun i => (xy i).2) *
            longCodePaperRealGaussianFactor (q := q) (R := R) β k (fun i => (xy i).1) *
            conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' k (fun i => (xy i).2))
          ∂(Measure.pi (fun _ : Fin (longCodePaperRealGaussianDim q R) => bivariateGaussian ρ))
        = ∫ w : (LongCodePaperRealCoord q → ℝ × ℝ) ×
            (longCodePaperRealInactiveIndex q R k → ℝ × ℝ),
            Function.uncurry G w ∂(μa.prod μr) := by
          rw [← hcomp]
          exact hI.symm
      _ = ∫ w : (LongCodePaperRealCoord q → ℝ × ℝ) ×
            (longCodePaperRealInactiveIndex q R k → ℝ × ℝ),
            Function.uncurry H w ∂(μa.prod μr) := by
          rw [← hGH]
      _ = ∫ zr : longCodePaperRealInactiveIndex q R k → ℝ × ℝ,
          ∫ za : LongCodePaperRealCoord q → ℝ × ℝ, H za zr ∂μa ∂μr := by
          simpa [Function.uncurry] using
            (MeasureTheory.integral_prod_symm (Function.uncurry H) hH_prod)
  have hinner :
      ∀ zr : longCodePaperRealInactiveIndex q R k → ℝ × ℝ,
        (∫ za : LongCodePaperRealCoord q → ℝ × ℝ, H za zr ∂μa)
          =
        A
          (longCodePaperRealSplitAssemble (q := q) (R := R) k
            (fun _ => 0) (fun s => (zr s).1))
          (longCodePaperRealSplitAssemble (q := q) (R := R) k
            (fun _ => 0) (fun s => (zr s).2)) * weight := by
    intro zr
    dsimp [H, weight]
    let F : (LongCodePaperRealCoord q → ℝ × ℝ) → ℂ := fun za =>
      longCodePaperRealGaussianFactor (q := q) (R := R) β k
          (longCodePaperRealSplitAssemble (q := q) (R := R) k
            (fun u => (za u).1) (fun _ => 0)) *
        conj
          (longCodePaperRealGaussianFactor (q := q) (R := R) β' k
            (longCodePaperRealSplitAssemble (q := q) (R := R) k
              (fun u => (za u).2) (fun _ => 0)))
    calc
      ∫ za : LongCodePaperRealCoord q → ℝ × ℝ,
          A
            (longCodePaperRealSplitAssemble (q := q) (R := R) k
              (fun _ => 0) (fun s => (zr s).1))
            (longCodePaperRealSplitAssemble (q := q) (R := R) k
              (fun _ => 0) (fun s => (zr s).2)) * F za ∂μa
        =
      A
        (longCodePaperRealSplitAssemble (q := q) (R := R) k
          (fun _ => 0) (fun s => (zr s).1))
        (longCodePaperRealSplitAssemble (q := q) (R := R) k
          (fun _ => 0) (fun s => (zr s).2)) *
        ∫ za : LongCodePaperRealCoord q → ℝ × ℝ, F za ∂μa := by
          simpa [F, mul_assoc] using
            (MeasureTheory.integral_const_mul
              (μ := μa)
              (r := A
                (longCodePaperRealSplitAssemble (q := q) (R := R) k
                  (fun _ => 0) (fun s => (zr s).1))
                (longCodePaperRealSplitAssemble (q := q) (R := R) k
                  (fun _ => 0) (fun s => (zr s).2)))
              (f := F))
      _ =
      A
        (longCodePaperRealSplitAssemble (q := q) (R := R) k
          (fun _ => 0) (fun s => (zr s).1))
        (longCodePaperRealSplitAssemble (q := q) (R := R) k
          (fun _ => 0) (fun s => (zr s).2)) * weight := by
          rw [integral_active_bivariate_longCodePaperRealGaussianFactor_mul_conj_eq_ite
            (ρ := ρ) (hρ := hρ) (k := k) (β := β) (β' := β')]
  rw [hsplit]
  rw [integral_congr_ae (Filter.Eventually.of_forall hinner)]
  have hconst :
      ∫ zr : longCodePaperRealInactiveIndex q R k → ℝ × ℝ,
        A
          (longCodePaperRealSplitAssemble (q := q) (R := R) k
            (fun _ => 0) (fun s => (zr s).1))
          (longCodePaperRealSplitAssemble (q := q) (R := R) k
            (fun _ => 0) (fun s => (zr s).2)) * weight ∂μr =
        weight *
          ∫ zr : longCodePaperRealInactiveIndex q R k → ℝ × ℝ,
            A
              (longCodePaperRealSplitAssemble (q := q) (R := R) k
                (fun _ => 0) (fun s => (zr s).1))
              (longCodePaperRealSplitAssemble (q := q) (R := R) k
                (fun _ => 0) (fun s => (zr s).2)) ∂μr := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (MeasureTheory.integral_const_mul
        (μ := μr)
        (r := weight)
        (f := fun zr : longCodePaperRealInactiveIndex q R k → ℝ × ℝ =>
          A
            (longCodePaperRealSplitAssemble (q := q) (R := R) k
              (fun _ => 0) (fun s => (zr s).1))
            (longCodePaperRealSplitAssemble (q := q) (R := R) k
              (fun _ => 0) (fun s => (zr s).2))))
  rw [hconst]
  rw [gaussianExpectationC_eq_split_zeroActive_of_update_invariant
    (ρ := ρ) (k := k) (A := A) hAx hAy]

lemma finset_prod_longCodePaperRealGaussianFactor_update_of_not_mem
    {q R : ℕ} [NeZero q]
    (s : Finset (Fin R)) {k : Fin R} (hk : k ∉ s)
    (β : LongCodePoint q R)
    (u : LongCodePaperRealCoord q)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) (t : ℝ) :
    (∏ j ∈ s, longCodePaperRealGaussianFactor (q := q) (R := R) β j
      (Function.update y ((longCodePaperRealGaussianEquiv q R) (k, u)) t)) =
    ∏ j ∈ s, longCodePaperRealGaussianFactor (q := q) (R := R) β j y := by
  classical
  refine Finset.prod_congr rfl ?_
  intro j hj
  have hjne : j ≠ k := by
    intro h
    subst h
    exact hk hj
  exact longCodePaperRealGaussianFactor_update_of_ne (q := q) (R := R)
    (β := β) hjne u y t

lemma norm_finset_prod_longCodePaperRealGaussianFactor_le_two_mul_outerMaxDom_pow
    {q R : ℕ} [NeZero q]
    (s : Finset (Fin R)) (β : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    ‖∏ j ∈ s, longCodePaperRealGaussianFactor (q := q) (R := R) β j y‖
      ≤
    (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R := by
  classical
  have hconst_ge_one :
      1 ≤ 2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by
    have hone := one_le_longCodePaperRealChainOuterMaxDom (q := q) (R := R) y
    nlinarith
  calc
    ‖∏ j ∈ s, longCodePaperRealGaussianFactor (q := q) (R := R) β j y‖
      ≤
    ∏ j ∈ s, ‖longCodePaperRealGaussianFactor (q := q) (R := R) β j y‖ := by
      exact Finset.norm_prod_le _ _
    _ ≤
    ∏ _j ∈ s, 2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ =>
        norm_longCodePaperRealGaussianFactor_le_two_mul_outerMaxDom
          (q := q) (R := R) β j y
    _ ≤
    ∏ _j : Fin R, 2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by
      exact Finset.prod_le_prod_of_subset_of_one_le₀
        (by intro j hj; exact Finset.mem_univ j)
        (fun _ _ => by positivity)
        (fun _ _ _ => hconst_ge_one)
    _ = (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R := by
      simp

lemma memLp_two_finset_prod_longCodePaperRealGaussianFactor
    {q R : ℕ} [NeZero q]
    (s : Finset (Fin R)) (β : LongCodePoint q R) :
    MemLp
      (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        ∏ j ∈ s, longCodePaperRealGaussianFactor (q := q) (R := R) β j y)
      2
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
  classical
  let F : (Fin (longCodePaperRealGaussianDim q R) → ℝ) → ℂ := fun y =>
    ∏ j ∈ s, longCodePaperRealGaussianFactor (q := q) (R := R) β j y
  have hF_meas : Measurable F := by
    exact Finset.measurable_prod _ fun j _ =>
      measurable_longCodePaperRealGaussianFactor (q := q) (R := R) β j
  rw [memLp_two_iff_integrable_sq_norm hF_meas.aestronglyMeasurable]
  refine Integrable.mono'
    ((integrable_longCodePaperRealChainOuterMaxDom_pow
      (q := q) (R := R) (2 * R)).const_mul ((2 : ℝ) ^ (2 * R)))
    ((hF_meas.norm.pow_const 2).aestronglyMeasurable) ?_
  filter_upwards with y
  have hnorm :=
    norm_finset_prod_longCodePaperRealGaussianFactor_le_two_mul_outerMaxDom_pow
      (q := q) (R := R) s β y
  rw [Real.norm_of_nonneg (sq_nonneg ‖F y‖)]
  calc
    ‖F y‖ ^ (2 : ℕ)
      ≤ ((2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R) ^ (2 : ℕ) := by
        exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ (2 * R) := by
      rw [← pow_mul]
      ring_nf
    _ =
      ((2 : ℝ) ^ (2 * R)) *
        longCodePaperRealChainOuterMaxDom (q := q) (R := R) y ^ (2 * R) := by
        rw [mul_pow]

lemma integrable_bivariate_longCodePaperRealGaussianFactor_finset_prod_mul_conj
    {q R : ℕ} [NeZero q]
    (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (s : Finset (Fin R)) (β β' : LongCodePoint q R) :
    Integrable
      (fun xy : Fin (longCodePaperRealGaussianDim q R) → ℝ × ℝ =>
        (∏ j ∈ s, longCodePaperRealGaussianFactor (q := q) (R := R) β j
          (fun i => (xy i).1)) *
          conj (∏ j ∈ s, longCodePaperRealGaussianFactor (q := q) (R := R) β' j
            (fun i => (xy i).2)))
      (Measure.pi (fun _ : Fin (longCodePaperRealGaussianDim q R) => bivariateGaussian ρ)) := by
  classical
  let n := longCodePaperRealGaussianDim q R
  let μ := Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  let Fx : (Fin n → ℝ) → ℂ := fun x =>
    ∏ j ∈ s, longCodePaperRealGaussianFactor (q := q) (R := R) β j x
  let Gy : (Fin n → ℝ) → ℂ := fun y =>
    ∏ j ∈ s, longCodePaperRealGaussianFactor (q := q) (R := R) β' j y
  have hρsq : ρ ^ (2 : ℕ) ≤ 1 := by
    nlinarith [hρ.1, hρ.2]
  have hFx : MemLp Fx 2 (Gaussian.gaussianPi n) := by
    simpa [Fx, n] using
      memLp_two_finset_prod_longCodePaperRealGaussianFactor
        (q := q) (R := R) s β
  have hGy0 : MemLp Gy 2 (Gaussian.gaussianPi n) := by
    simpa [Gy, n] using
      memLp_two_finset_prod_longCodePaperRealGaussianFactor
        (q := q) (R := R) s β'
  have hGy_meas : Measurable Gy := by
    exact Finset.measurable_prod _ fun j _ =>
      measurable_longCodePaperRealGaussianFactor (q := q) (R := R) β' j
  have hGy : MemLp (fun y => conj (Gy y)) 2 (Gaussian.gaussianPi n) := by
    refine hGy0.congr_norm ?_ ?_
    · exact
        (Complex.continuous_conj.measurable.comp hGy_meas).aestronglyMeasurable
    · filter_upwards with y
      simp
  have hX :
      MemLp (fun xy : Fin n → ℝ × ℝ => Fx (fun i => (xy i).1)) 2 μ := by
    let hbase :=
      hFx.comp_measurePreserving (Gaussian.Hermite.measurePreserving_X (n := n) ρ)
    convert hbase using 1
    ext xy
    simp
  have hY :
      MemLp (fun xy : Fin n → ℝ × ℝ => conj (Gy (fun i => (xy i).2))) 2 μ := by
    let hbase :=
      hGy.comp_measurePreserving
        (Gaussian.measurePreserving_Y_of_sq_le_one (n := n) ρ hρsq)
    convert hbase using 1
    ext xy
    simp
  convert (MemLp.integrable_mul (p := 2) (q := 2) hX hY) using 1

lemma gaussianExpectationC_longCodePaperRealGaussianFactor_finset_prod_mul_conj_eq_prod_weight_of_integrable_subsets
    {q R : ℕ} [NeZero q]
    (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (s : Finset (Fin R)) (β β' : LongCodePoint q R)
    (h_int : ∀ t : Finset (Fin R), t ⊆ s →
      Integrable
        (fun xy : Fin (longCodePaperRealGaussianDim q R) → ℝ × ℝ =>
          (∏ j ∈ t, longCodePaperRealGaussianFactor (q := q) (R := R) β j (fun i => (xy i).1)) *
            conj (∏ j ∈ t, longCodePaperRealGaussianFactor (q := q) (R := R) β' j
              (fun i => (xy i).2)))
        (Measure.pi (fun _ : Fin (longCodePaperRealGaussianDim q R) => bivariateGaussian ρ))) :
    gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
      (fun x y =>
        (∏ j ∈ s, longCodePaperRealGaussianFactor (q := q) (R := R) β j x) *
          conj (∏ j ∈ s, longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)) =
      ∏ j ∈ s,
        if β j = β' j then if β j = 0 then (1 : ℂ) else (ρ : ℂ) else 0 := by
  classical
  revert h_int
  refine Finset.induction_on s ?base ?step
  · intro h_int
    simp [gaussianExpectationC_const]
  · intro k s hk ih h_int
    let weight : Fin R → ℂ := fun j =>
      if β j = β' j then if β j = 0 then (1 : ℂ) else (ρ : ℂ) else 0
    let A : (Fin (longCodePaperRealGaussianDim q R) → ℝ) →
        (Fin (longCodePaperRealGaussianDim q R) → ℝ) → ℂ := fun x y =>
      (∏ j ∈ s, longCodePaperRealGaussianFactor (q := q) (R := R) β j x) *
        conj (∏ j ∈ s, longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)
    have hAx : ∀ x y : Fin (longCodePaperRealGaussianDim q R) → ℝ,
        ∀ u : LongCodePaperRealCoord q, ∀ t : ℝ,
          A (Function.update x ((longCodePaperRealGaussianEquiv q R) (k, u)) t) y = A x y := by
      intro x y u t
      dsimp [A]
      rw [finset_prod_longCodePaperRealGaussianFactor_update_of_not_mem
        (q := q) (R := R) s hk β u x t]
    have hAy : ∀ x y : Fin (longCodePaperRealGaussianDim q R) → ℝ,
        ∀ u : LongCodePaperRealCoord q, ∀ t : ℝ,
          A x (Function.update y ((longCodePaperRealGaussianEquiv q R) (k, u)) t) = A x y := by
      intro x y u t
      dsimp [A]
      rw [finset_prod_longCodePaperRealGaussianFactor_update_of_not_mem
        (q := q) (R := R) s hk β' u y t]
    have hprod_int :
        Integrable
          (fun xy : Fin (longCodePaperRealGaussianDim q R) → ℝ × ℝ =>
            A (fun i => (xy i).1) (fun i => (xy i).2) *
              longCodePaperRealGaussianFactor (q := q) (R := R) β k (fun i => (xy i).1) *
              conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' k (fun i => (xy i).2)))
          (Measure.pi (fun _ : Fin (longCodePaperRealGaussianDim q R) => bivariateGaussian ρ)) := by
      refine (h_int (insert k s) (by intro j hj; exact hj)).congr ?_
      filter_upwards with xy
      dsimp [A]
      rw [Finset.prod_insert hk, Finset.prod_insert hk]
      simp [mul_assoc, mul_left_comm, mul_comm]
    have hactive :=
      gaussianExpectationC_mul_longCodePaperRealGaussianFactor_mul_conj_eq_weight_of_update_invariant
        (q := q) (R := R) ρ hρ k β β' A hAx hAy hprod_int
    have hleft :
        gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
          (fun x y =>
            (∏ j ∈ insert k s, longCodePaperRealGaussianFactor (q := q) (R := R) β j x) *
              conj (∏ j ∈ insert k s, longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)) =
        gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
          (fun x y =>
            A x y *
              longCodePaperRealGaussianFactor (q := q) (R := R) β k x *
              conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' k y)) := by
      apply gaussianExpectationC_eq_of_pointwise
      intro x y
      dsimp [A]
      rw [Finset.prod_insert hk, Finset.prod_insert hk]
      simp [mul_assoc, mul_left_comm, mul_comm]
    rw [hleft, hactive]
    have h_int_s : ∀ t : Finset (Fin R), t ⊆ s →
      Integrable
        (fun xy : Fin (longCodePaperRealGaussianDim q R) → ℝ × ℝ =>
          (∏ j ∈ t, longCodePaperRealGaussianFactor (q := q) (R := R) β j (fun i => (xy i).1)) *
            conj (∏ j ∈ t, longCodePaperRealGaussianFactor (q := q) (R := R) β' j
              (fun i => (xy i).2)))
        (Measure.pi (fun _ : Fin (longCodePaperRealGaussianDim q R) => bivariateGaussian ρ)) := by
      intro t ht
      exact h_int t (fun j hj => Finset.mem_insert_of_mem (ht hj))
    rw [ih h_int_s]
    rw [Finset.prod_insert hk]

lemma prod_longCodePoint_nonzero_weight_eq_pow_degree
    {q R : ℕ} [NeZero q] (ρ : ℂ) (β : LongCodePoint q R) :
    (∏ j : Fin R, if β j = 0 then (1 : ℂ) else ρ) =
      ρ ^ longCodeDegree (q := q) β := by
  classical
  rw [longCodeDegree]
  have hprod :
      (∏ j : Fin R, if β j = 0 then (1 : ℂ) else ρ) =
        ∏ j ∈ longCodeSupport (q := q) β, ρ := by
    rw [longCodeSupport]
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl ?_
    intro j hj
    by_cases hzero : β j = 0
    · simp [hzero]
    · simp [hzero]
  rw [hprod]
  simp

lemma prod_longCodePaperRealGaussianFactor_corrWeight_eq_ite
    {q R : ℕ} [NeZero q] (ρ : ℝ) (β β' : LongCodePoint q R) :
    (∏ j : Fin R,
      if β j = β' j then
        if β j = 0 then (1 : ℂ) else (ρ : ℂ)
      else 0) =
      if β = β' then (ρ : ℂ) ^ longCodeDegree (q := q) β else 0 := by
  classical
  by_cases hEq : β = β'
  · subst β'
    simp [prod_longCodePoint_nonzero_weight_eq_pow_degree]
  · rw [ite_eq_right hEq]
    obtain ⟨j, hj⟩ : ∃ j : Fin R, β j ≠ β' j := by
      by_contra hnone
      apply hEq
      funext j
      by_contra hj
      exact hnone ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

lemma gaussianExpectationC_longCodePaperRealGaussianFactor_prod_mul_conj_eq_ite
    {q R : ℕ} [NeZero q]
    (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (β β' : LongCodePoint q R) :
    gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
      (fun x y =>
        (∏ j : Fin R, longCodePaperRealGaussianFactor (q := q) (R := R) β j x) *
          conj (∏ j : Fin R, longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)) =
      if β = β' then (ρ : ℂ) ^ longCodeDegree (q := q) β else 0 := by
  classical
  have hfin :=
    gaussianExpectationC_longCodePaperRealGaussianFactor_finset_prod_mul_conj_eq_prod_weight_of_integrable_subsets
      (q := q) (R := R) ρ hρ Finset.univ β β'
      (by
        intro t ht
        exact
          integrable_bivariate_longCodePaperRealGaussianFactor_finset_prod_mul_conj
            (q := q) (R := R) ρ hρ t β β')
  rw [show
      gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
        (fun x y =>
          (∏ j : Fin R, longCodePaperRealGaussianFactor (q := q) (R := R) β j x) *
            conj (∏ j : Fin R, longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)) =
      gaussianExpectationC (longCodePaperRealGaussianDim q R) ρ
        (fun x y =>
          (∏ j ∈ Finset.univ,
              longCodePaperRealGaussianFactor (q := q) (R := R) β j x) *
            conj (∏ j ∈ Finset.univ,
              longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)) by
        simp]
  rw [hfin]
  exact prod_longCodePaperRealGaussianFactor_corrWeight_eq_ite (q := q) (R := R) ρ β β'

end

end UniqueGames.ConstantRegime
