import UniqueGames.LongCodeMOO.Gaussian.Polynomial
import UniqueGames.ConstantRegime.InfluenceList.TwoEndpoint.FinitePreprocessing
import Mathlib.Basic.Complex.BigOperators

/-!
# UniqueGames.ConstantRegime.InfluenceList.GaussianCross.Realization

Exact two-endpoint Gaussian realization of the low-degree long-code cross
Fourier sum.

This is the finite Fourier/Hermite algebra bridge in the long-code product route.  It
does not prove the clipping/product-overlap estimate; it shows that the
smoothed low-degree cross object is already a Gaussian cross-stability of the
canonical Gaussian polynomials.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
open scoped ComplexConjugate
open Gaussian

noncomputable section

/-- Two-function Gaussian noise cross-stability. -/
def gaussianCrossStability
    (n : ℕ) (ρ : ℝ)
    (f g : (Fin n → ℝ) → ℝ) : ℝ :=
  Gaussian.gaussianExpectation (n := n) ρ (fun x y => f x * g y)

lemma re_ofReal_pow_mul_conj
    (ρ : ℝ) (k : ℕ) (z w : ℂ) :
    (((ρ : ℂ) ^ k) * z * conj w).re =
      ρ ^ k * (z.re * w.re + z.im * w.im) := by
  have hpow : ((ρ : ℂ) ^ k) = ((ρ ^ k : ℝ) : ℂ) := by
    simp
  have hre : (((ρ : ℂ) ^ k).re) = ρ ^ k := by
    change (((ρ : ℂ) ^ k).re) = (((ρ ^ k : ℝ) : ℂ).re)
    exact congrArg Complex.re hpow
  have him : (((ρ : ℂ) ^ k).im) = 0 := by
    change (((ρ : ℂ) ^ k).im) = (((ρ ^ k : ℝ) : ℂ).im)
    exact congrArg Complex.im hpow
  simp [Complex.mul_re, hre, him]
  ring

/--
Cross-stability of two finite Hermite sums with the same basis.

The diagonal version already exists as `gaussianNoiseStability_mooFiniteHermiteSum`;
this is the bilinear form needed for two endpoint functions.
-/
lemma gaussianCrossStability_mooFiniteHermiteSum
    {n : ℕ} {ι : Type*} [Fintype ι]
    (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (s : Finset ι) (α : ι → Fin n → ℕ) (c d : ι → ℝ)
    (hinj : Set.InjOn α ↑s) :
    gaussianCrossStability n ρ
        (mooFiniteHermiteSum (n := n) s α c)
        (mooFiniteHermiteSum (n := n) s α d)
      =
    Finset.sum s (fun i => ρ ^ multiDegree (n := n) (α i) * c i * d i) := by
  have hterm_int :
      ∀ i ∈ s, ∀ j ∈ s,
        MeasureTheory.Integrable
          (fun xy : Fin n → ℝ × ℝ =>
            (c i * d j) *
              (hermiteNormalizedMulti (n := n) (α i) (fun k => (xy k).1) *
                hermiteNormalizedMulti (n := n) (α j) (fun k => (xy k).2)))
          (MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
    intro i hi j hj
    have hXi :
        MeasureTheory.MemLp
          (fun xy : Fin n → ℝ × ℝ =>
            hermiteNormalizedMulti (n := n) (α i) (fun k => (xy k).1))
          2
          (MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
      change MeasureTheory.MemLp
        (hermiteNormalizedMulti (n := n) (α i) ∘ Gaussian.Hermite.X (n := n)) 2
        (Gaussian.Hermite.μbiv (n := n) ρ)
      exact (hermiteNormalizedMulti_memLp_two_gaussianPi (n := n) (α i)).comp_measurePreserving
        (Gaussian.Hermite.measurePreserving_X (n := n) ρ)
    have hYj :
        MeasureTheory.MemLp
          (fun xy : Fin n → ℝ × ℝ =>
            hermiteNormalizedMulti (n := n) (α j) (fun k => (xy k).2))
          2
          (MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
      have hρsq : ρ ^ 2 ≤ 1 := by nlinarith [hρ.1, hρ.2]
      change MeasureTheory.MemLp
        (hermiteNormalizedMulti (n := n) (α j) ∘ Gaussian.Hermite.Y (n := n)) 2
        (Gaussian.Hermite.μbiv (n := n) ρ)
      exact (hermiteNormalizedMulti_memLp_two_gaussianPi (n := n) (α j)).comp_measurePreserving
        (Gaussian.measurePreserving_Y_of_sq_le_one (n := n) ρ hρsq)
    exact (MeasureTheory.MemLp.integrable_mul (p := 2) (q := 2) hXi hYj).const_mul (c i * d j)
  have hsum_int :
      ∀ i ∈ s,
        MeasureTheory.Integrable
          (fun xy : Fin n → ℝ × ℝ =>
            Finset.sum s (fun j =>
              (c i * d j) *
                (hermiteNormalizedMulti (n := n) (α i) (fun k => (xy k).1) *
                  hermiteNormalizedMulti (n := n) (α j) (fun k => (xy k).2))))
          (MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
    intro i hi
    exact MeasureTheory.integrable_finsetSum s (fun j hj => hterm_int i hi j hj)
  unfold gaussianCrossStability Gaussian.gaussianExpectation mooFiniteHermiteSum
  have hexpand :
      (fun xy : Fin n → ℝ × ℝ =>
        (Finset.sum s (fun i => c i * hermiteNormalizedMulti (n := n) (α i) (fun k => (xy k).1))) *
          (Finset.sum s (fun i => d i * hermiteNormalizedMulti (n := n) (α i) (fun k => (xy k).2)))) =
      fun xy : Fin n → ℝ × ℝ =>
        Finset.sum s (fun i =>
          Finset.sum s (fun j =>
            (c i * d j) *
              (hermiteNormalizedMulti (n := n) (α i) (fun k => (xy k).1) *
                hermiteNormalizedMulti (n := n) (α j) (fun k => (xy k).2)))) := by
    funext xy
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    refine Finset.sum_congr rfl ?_
    intro j hj
    ring
  rw [hexpand]
  rw [MeasureTheory.integral_finsetSum]
  · calc
      Finset.sum s (fun i =>
        ∫ (a : Fin n → ℝ × ℝ),
          Finset.sum s (fun j =>
            (c i * d j) *
              (hermiteNormalizedMulti (n := n) (α i) (fun k => (a k).1) *
                hermiteNormalizedMulti (n := n) (α j) (fun k => (a k).2)))
          ∂MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ))
        =
      Finset.sum s (fun i =>
        Finset.sum s (fun j =>
          (c i * d j) * (if α i = α j then ρ ^ multiDegree (n := n) (α i) else 0))) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [MeasureTheory.integral_finsetSum]
          · refine Finset.sum_congr rfl ?_
            intro j hj
            have hcorr :=
              correlatedExpectation_hermiteNormalizedMulti
                (n := n) (α i) (α j) ρ hρ
            simpa [Gaussian.gaussianExpectation, MeasureTheory.integral_const_mul,
              mul_assoc, mul_left_comm, mul_comm] using
              congrArg (fun x => (c i * d j) * x) hcorr
          · intro j hj
            exact hterm_int i hi j hj
    _ =
      Finset.sum s (fun i => (c i * d i) * (ρ ^ multiDegree (n := n) (α i))) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hdiag :
            Finset.sum s (fun j =>
              (c i * d j) * (if α i = α j then ρ ^ multiDegree (n := n) (α i) else 0))
              =
            (c i * d i) * (ρ ^ multiDegree (n := n) (α i)) := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j hj hji
            have hneq : α i ≠ α j := by
              intro hij
              exact hji (hinj (by simpa using hj) (by simpa using hi) hij.symm)
            simp [hneq]
          · intro his
            exact (his hi).elim
        exact hdiag
    _ = Finset.sum s (fun i => ρ ^ multiDegree (n := n) (α i) * c i * d i) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        ring
  · intro i hi
    exact hsum_int i hi

/-- Real-valued low-degree two-function Fourier cross sum. -/
def longCodeLowDegreeWeightedFourierCross
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ)
    (f g : LongCodeRealFunc q R) : ℝ :=
  (longCodeLowDegreeCrossWeightedFourierSumC (q := q) (R := R) ρ d f g).re

lemma longCodeLowDegreeWeightedFourierCross_eq_mean_mul_add_nonzero_sum
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ)
    (f g : LongCodeRealFunc q R) :
    longCodeLowDegreeWeightedFourierCross (q := q) (R := R) ρ d f g =
      longCodeMean f * longCodeMean g +
        Finset.sum (longCodeLowDegreeNonzeroFinset (q := q) (R := R) d) (fun β =>
          ρ ^ longCodeDegree (q := q) β *
            ((longCodeFourierCoeffReal (q := q) (R := R) f β).re *
                (longCodeFourierCoeffReal (q := q) (R := R) g β).re +
              (longCodeFourierCoeffReal (q := q) (R := R) f β).im *
                (longCodeFourierCoeffReal (q := q) (R := R) g β).im)) := by
  unfold longCodeLowDegreeWeightedFourierCross longCodeLowDegreeCrossWeightedFourierSumC
  have hsplit :
      (Finset.sum
        (Finset.univ.filter fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d)
        (fun α =>
          ((ρ : ℂ) ^ longCodeDegree (q := q) α) *
            longCodeFourierCoeffReal (q := q) (R := R) f α *
              conj (longCodeFourierCoeffReal (q := q) (R := R) g α))).re
      =
      longCodeMean f * longCodeMean g +
        (Finset.sum (longCodeLowDegreeNonzeroFinset (q := q) (R := R) d)
          (fun α =>
            ((ρ : ℂ) ^ longCodeDegree (q := q) α) *
              longCodeFourierCoeffReal (q := q) (R := R) f α *
                conj (longCodeFourierCoeffReal (q := q) (R := R) g α))).re := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (s := Finset.univ.filter
        (fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d))
      (p := fun α : LongCodePoint q R => α ≠ 0)]
    have hfilter_ne :
        Finset.filter (fun α : LongCodePoint q R => α ≠ 0)
            (Finset.univ.filter fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d)
          =
        longCodeLowDegreeNonzeroFinset (q := q) (R := R) d := by
      ext α
      simp [longCodeLowDegreeNonzeroFinset, and_comm]
    have hfilter_eq :
        Finset.filter (fun α : LongCodePoint q R => ¬ α ≠ 0)
            (Finset.univ.filter fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d)
          =
        ({0} : Finset (LongCodePoint q R)) := by
      ext α
      constructor
      · intro hα
        simp at hα
        rcases hα with ⟨hdeg, hzero⟩
        simpa using hzero
      · intro hα
        simp at hα
        subst α
        simp [longCodeDegree, longCodeSupport]
    rw [hfilter_ne, hfilter_eq]
    simp [longCodeFourierCoeffReal_zero_eq_mean, longCodeDegree, longCodeSupport]
    ring
  rw [hsplit]
  congr 1
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl ?_
  intro β hβ
  exact re_ofReal_pow_mul_conj ρ (longCodeDegree (q := q) β)
    (longCodeFourierCoeffReal (q := q) (R := R) f β)
    (longCodeFourierCoeffReal (q := q) (R := R) g β)

theorem gaussianCrossStability_longCodeCanonicalGaussianPoly
    {q R : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (d : ℕ) (f g : LongCodeRealFunc q R) :
    gaussianCrossStability
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        ρ
        (longCodeCanonicalGaussianPoly (q := q) (R := R) d f)
        (longCodeCanonicalGaussianPoly (q := q) (R := R) d g)
      =
    longCodeMean f * longCodeMean g +
      Finset.sum (longCodeLowDegreeNonzeroFinset (q := q) (R := R) d) (fun β =>
        ρ ^ longCodeDegree (q := q) β *
          ((longCodeFourierCoeffReal (q := q) (R := R) f β).re *
              (longCodeFourierCoeffReal (q := q) (R := R) g β).re +
            (longCodeFourierCoeffReal (q := q) (R := R) f β).im *
              (longCodeFourierCoeffReal (q := q) (R := R) g β).im)) := by
  have hcross :=
    gaussianCrossStability_mooFiniteHermiteSum
      (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (ι := Option (longCodeCanonicalGaussianIndex (q := q) (R := R) d))
      ρ hρ Finset.univ
      (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d)
      (longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d f)
      (longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d g)
      (by
        intro u hu v hv huv
        exact longCodeCanonicalGaussianMultiIndex_injective
          (q := q) (R := R) d (by simp) (by simp) huv)
  have hcross' :
      gaussianCrossStability
          (longCodeCanonicalGaussianDim (q := q) (R := R) d)
          ρ
          (longCodeCanonicalGaussianPoly (q := q) (R := R) d f)
          (longCodeCanonicalGaussianPoly (q := q) (R := R) d g)
        =
      Finset.sum Finset.univ (fun i =>
        ρ ^ multiDegree (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
            (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d i) *
          longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d f i *
          longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d g i) := by
    simpa [longCodeCanonicalGaussianPoly] using hcross
  let idx := longCodeCanonicalGaussianIndex (q := q) (R := R) d
  let A : Option idx → ℝ := fun i =>
    ρ ^ multiDegree (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d i) *
      longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d f i *
      longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d g i
  have hsplit :
      Finset.sum (Finset.univ : Finset (Option idx)) A =
        A none + Finset.sum (Finset.univ : Finset idx) (fun v => A (some v)) := by
    rw [univ_option idx, Finset.sum_insertNone]
  rw [hcross', hsplit]
  have hnone :
      A none = longCodeMean f * longCodeMean g := by
    simp [A, longCodeCanonicalGaussianCoeffWithConst, longCodeCanonicalGaussianMultiIndex,
      multiDegree, longCodeDegree, longCodeSupport]
  rw [hnone]
  have hnonconst :
      Finset.sum (Finset.univ : Finset idx) (fun v => A (some v)) =
        Finset.sum (longCodeLowDegreeNonzeroFinset (q := q) (R := R) d) (fun β =>
          ρ ^ longCodeDegree (q := q) β *
            ((longCodeFourierCoeffReal (q := q) (R := R) f β).re *
                (longCodeFourierCoeffReal (q := q) (R := R) g β).re +
              (longCodeFourierCoeffReal (q := q) (R := R) f β).im *
                (longCodeFourierCoeffReal (q := q) (R := R) g β).im)) := by
    classical
    let e : idx ≃ (↥(longCodeLowDegreeNonzeroFinset (q := q) (R := R) d) × Fin 2) :=
      { toFun := fun v => (v.1.1, v.2)
        invFun := fun ub => ⟨⟨ub.1, by simp⟩, ub.2⟩
        left_inv := by
          intro v
          cases v
          rfl
        right_inv := by
          intro ub
          cases ub
          rfl }
    calc
      ∑ v : idx, A (some v)
          = ∑ ub : (↥(longCodeLowDegreeNonzeroFinset (q := q) (R := R) d) × Fin 2),
              A (some (e.symm ub)) := by
                exact Fintype.sum_equiv e (fun v => A (some v))
                  (fun ub => A (some (e.symm ub))) (by intro v; simp [e])
      _ = ∑ ub : (↥(longCodeLowDegreeNonzeroFinset (q := q) (R := R) d) × Fin 2),
            let β : LongCodePoint q R := ub.1
            let b : Fin 2 := ub.2
            (ρ ^ longCodeDegree (q := q) β) *
              (if b = 0 then
                (longCodeFourierCoeffReal (q := q) (R := R) f β).re *
                  (longCodeFourierCoeffReal (q := q) (R := R) g β).re
              else
                (longCodeFourierCoeffReal (q := q) (R := R) f β).im *
                  (longCodeFourierCoeffReal (q := q) (R := R) g β).im) := by
          refine Fintype.sum_congr
            (fun ub => A (some (e.symm ub)))
            (fun ub =>
              let β : LongCodePoint q R := ub.1
              let b : Fin 2 := ub.2
              (ρ ^ longCodeDegree (q := q) β) *
                (if b = 0 then
                  (longCodeFourierCoeffReal (q := q) (R := R) f β).re *
                    (longCodeFourierCoeffReal (q := q) (R := R) g β).re
                else
                  (longCodeFourierCoeffReal (q := q) (R := R) f β).im *
                  (longCodeFourierCoeffReal (q := q) (R := R) g β).im))
            (fun ub => ?_)
          have hub : e (e.symm ub) = ub := e.apply_symm_apply ub
          have hβ : (e.symm ub).1.1 = ub.1.1 := by
            change (e (e.symm ub)).1.1 = ub.1.1
            exact congrArg (fun z => z.1.1) hub
          have hb : (e.symm ub).2 = ub.2 := by
            change (e (e.symm ub)).2 = ub.2
            exact congrArg Prod.snd hub
          simp [A, hβ, hb, longCodeCanonicalGaussianCoeffWithConst,
            longCodeCanonicalGaussianCoeff, longCodeCanonicalGaussianMultiIndex,
            multiDegree_mooSingleCoordMultiIndex]
          split_ifs <;> ring
      _ = ∑ β : ↥(longCodeLowDegreeNonzeroFinset (q := q) (R := R) d),
            (ρ ^ longCodeDegree (q := q) (β : LongCodePoint q R)) *
              ((longCodeFourierCoeffReal (q := q) (R := R) f β).re *
                  (longCodeFourierCoeffReal (q := q) (R := R) g β).re +
                (longCodeFourierCoeffReal (q := q) (R := R) f β).im *
                  (longCodeFourierCoeffReal (q := q) (R := R) g β).im) := by
          rw [Fintype.sum_prod_type]
          refine Fintype.sum_congr
            (fun β : ↥(longCodeLowDegreeNonzeroFinset (q := q) (R := R) d) =>
              ∑ b : Fin 2,
                (ρ ^ longCodeDegree (q := q) (β : LongCodePoint q R)) *
                  (if b = 0 then
                    (longCodeFourierCoeffReal (q := q) (R := R) f β).re *
                      (longCodeFourierCoeffReal (q := q) (R := R) g β).re
                  else
                    (longCodeFourierCoeffReal (q := q) (R := R) f β).im *
                      (longCodeFourierCoeffReal (q := q) (R := R) g β).im))
            (fun β : ↥(longCodeLowDegreeNonzeroFinset (q := q) (R := R) d) =>
              (ρ ^ longCodeDegree (q := q) (β : LongCodePoint q R)) *
                ((longCodeFourierCoeffReal (q := q) (R := R) f β).re *
                    (longCodeFourierCoeffReal (q := q) (R := R) g β).re +
                  (longCodeFourierCoeffReal (q := q) (R := R) f β).im *
                    (longCodeFourierCoeffReal (q := q) (R := R) g β).im))
            (fun β => ?_)
          simp [Fin.sum_univ_two]
          ring
      _ = Finset.sum (longCodeLowDegreeNonzeroFinset (q := q) (R := R) d) (fun β =>
            (ρ ^ longCodeDegree (q := q) β) *
              ((longCodeFourierCoeffReal (q := q) (R := R) f β).re *
                  (longCodeFourierCoeffReal (q := q) (R := R) g β).re +
                (longCodeFourierCoeffReal (q := q) (R := R) f β).im *
                  (longCodeFourierCoeffReal (q := q) (R := R) g β).im)) := by
          simpa using
            (Finset.sum_attach
              (s := longCodeLowDegreeNonzeroFinset (q := q) (R := R) d)
              (f := fun β : LongCodePoint q R =>
                (ρ ^ longCodeDegree (q := q) β) *
                  ((longCodeFourierCoeffReal (q := q) (R := R) f β).re *
                      (longCodeFourierCoeffReal (q := q) (R := R) g β).re +
                    (longCodeFourierCoeffReal (q := q) (R := R) f β).im *
                      (longCodeFourierCoeffReal (q := q) (R := R) g β).im)))
  rw [hnonconst]

/--
Exact canonical Gaussian realization of the real low-degree cross Fourier sum.
-/
theorem longCodeLowDegreeWeightedFourierCross_eq_gaussianCrossStability_canonical
    {q R : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (d : ℕ) (f g : LongCodeRealFunc q R) :
    longCodeLowDegreeWeightedFourierCross (q := q) (R := R) ρ d f g =
      gaussianCrossStability
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        ρ
        (longCodeCanonicalGaussianPoly (q := q) (R := R) d f)
    (longCodeCanonicalGaussianPoly (q := q) (R := R) d g) := by
  rw [longCodeLowDegreeWeightedFourierCross_eq_mean_mul_add_nonzero_sum]
  rw [gaussianCrossStability_longCodeCanonicalGaussianPoly
    (q := q) (R := R) (ρ := ρ) hρ d f g]

/--
Smoothed fiberwise cross realization.  The existing smoothed Fourier identity
absorbs the smoothing scale into the combined correlation `rhoPrime * lam ^ 2`.
-/
theorem smoothedLowDegreeFiberComplexCross_eq_gaussianCanonicalCross
    {q R : ℕ} [NeZero q] {rhoPrime lam : ℝ}
    (hρ : 0 ≤ rhoPrime * lam ^ 2 ∧ rhoPrime * lam ^ 2 ≤ 1)
    (d : ℕ) (f g : LongCodeRealFunc q R) :
    (longCodeSmoothedLowDegreeFiberComplexCross
        (q := q) (R := R) rhoPrime lam d f g).re =
      gaussianCrossStability
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (rhoPrime * lam ^ 2)
        (longCodeCanonicalGaussianPoly (q := q) (R := R) d f)
        (longCodeCanonicalGaussianPoly (q := q) (R := R) d g) := by
  unfold longCodeSmoothedLowDegreeFiberComplexCross
  rw [longCodeComplexInner_smoothedLowDegreeByScaleC_noiseC_eq_lowDegreeCrossWeightedFourierSumC]
  simpa [longCodeLowDegreeWeightedFourierCross] using
    longCodeLowDegreeWeightedFourierCross_eq_gaussianCrossStability_canonical
      (q := q) (R := R) (ρ := rhoPrime * lam ^ 2) hρ d f g

/-- Partition-level exact canonical Gaussian realization of the smoothed cross. -/
theorem smoothedLowDegreePartitionComplexCross_eq_sum_gaussianCanonicalCross
    {q R : ℕ} [NeZero q] {rhoPrime lam : ℝ}
    (hρ : 0 ≤ rhoPrime * lam ^ 2 ∧ rhoPrime * lam ^ 2 ≤ 1)
    (d : ℕ) (h0 h1 : LongCodeInfluencePartition q R) :
    (longCodeSmoothedLowDegreePartitionComplexCross
        (q := q) (R := R) rhoPrime lam d h0 h1).re =
      ∑ a : LongCodeValue q,
        gaussianCrossStability
          (longCodeCanonicalGaussianDim (q := q) (R := R) d)
          (rhoPrime * lam ^ 2)
          (longCodeCanonicalGaussianPoly (q := q) (R := R) d (h0 a))
          (longCodeCanonicalGaussianPoly (q := q) (R := R) d (h1 a)) := by
  unfold longCodeSmoothedLowDegreePartitionComplexCross
  simp_rw [Complex.re_sum]
  refine Finset.sum_congr rfl ?_
  intro a _ha
  exact smoothedLowDegreeFiberComplexCross_eq_gaussianCanonicalCross
    (q := q) (R := R) hρ d (h0 a) (h1 a)

end

end UniqueGames.ConstantRegime
