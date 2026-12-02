import UniqueGames.LongCodeMOO.Gaussian.Polynomial
import UniqueGames.LongCodeMOO.Coordinates.Concrete.CanonicalStabilityExact
import Gaussian.NoiseStability.Clamp

/-!
# The explicit Gaussian witness for the canonical polynomial

This file packages the explicit low-degree canonical Gaussian polynomial
`longCodeCanonicalGaussianPoly` as a `MooGaussianWitness` (the Gaussian side of the
Mossel–O'Donnell–Oleszkiewicz (MOO) invariance comparison), by proving that it is measurable
and that it and its distance to the clamped function `Gaussian.clampFunction` are integrable
and square-integrable under the standard Gaussian product measure.

`UniqueGames.LongCodeMOO.Gaussian.Polynomial` proves the exact Gaussian mean and
noise-stability identities of this polynomial; here they give
`isMooUniformQaryCanonicalWitnessAt_longCodeCanonicalGaussianWitness`.
-/

namespace UniqueGames
section

open scoped BigOperators
open Gaussian

noncomputable section

lemma measurable_hermiteNormalizedMulti
    {n : ℕ} (α : Fin n → ℕ) :
    Measurable (hermiteNormalizedMulti (n := n) α) := by
  have hmulti : Measurable (hermiteMulti (n := n) α) := by
    unfold hermiteMulti
    exact
      Finset.measurable_prod _ fun i _ =>
        (Polynomial.continuous_aeval _).measurable.comp (measurable_pi_apply i)
  have hfun :
      hermiteNormalizedMulti (n := n) α =
        fun x => hermiteMulti (n := n) α x *
          (∏ i : Fin n, Real.sqrt ((α i).factorial : ℝ))⁻¹ := by
    funext x
    rw [hermiteNormalizedMulti]
    ring
  rw [hfun]
  exact hmulti.mul_const ((∏ i : Fin n, Real.sqrt ((α i).factorial : ℝ))⁻¹)

lemma integrable_mul_hermiteNormalizedMulti
    {n : ℕ} (α β : Fin n → ℕ) :
    MeasureTheory.Integrable
      (fun x =>
        hermiteNormalizedMulti (n := n) α x *
          hermiteNormalizedMulti (n := n) β x)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  unfold hermiteNormalizedMulti
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    (hermiteMulti_mul_integrable_gaussianPi (n := n) α β).const_mul
      (((∏ i : Fin n, Real.sqrt ((α i).factorial : ℝ)) *
        (∏ i : Fin n, Real.sqrt ((β i).factorial : ℝ)))⁻¹)

lemma measurable_mooFiniteHermiteSum
    {n : ℕ} {ι : Type*} [Fintype ι]
    (s : Finset ι) (α : ι → Fin n → ℕ) (c : ι → ℝ) :
    Measurable (mooFiniteHermiteSum (n := n) s α c) := by
  unfold mooFiniteHermiteSum
  exact Finset.measurable_sum _ (fun i _ =>
    (measurable_const.mul (measurable_hermiteNormalizedMulti (n := n) (α i))))

lemma integrable_mooFiniteHermiteSum
    {n : ℕ} {ι : Type*} [Fintype ι]
    (s : Finset ι) (α : ι → Fin n → ℕ) (c : ι → ℝ) :
    MeasureTheory.Integrable
      (mooFiniteHermiteSum (n := n) s α c)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  unfold mooFiniteHermiteSum
  refine MeasureTheory.integrable_finsetSum s ?_
  intro i hi
  exact (hermiteNormalizedMulti_integrable_gaussianPi (n := n) (α i)).const_mul (c i)

lemma integrable_sq_mooFiniteHermiteSum
    {n : ℕ} {ι : Type*} [Fintype ι]
    (s : Finset ι) (α : ι → Fin n → ℕ) (c : ι → ℝ) :
    MeasureTheory.Integrable
      (fun x => (mooFiniteHermiteSum (n := n) s α c x) ^ 2)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  have hmul :
      (fun x => (mooFiniteHermiteSum (n := n) s α c x) ^ 2)
        =
      (fun x =>
        Finset.sum s (fun i =>
          Finset.sum s (fun j =>
            (c i * c j) *
              (hermiteNormalizedMulti (n := n) (α i) x *
                hermiteNormalizedMulti (n := n) (α j) x)))) := by
    funext x
    unfold mooFiniteHermiteSum
    rw [pow_two, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    refine Finset.sum_congr rfl ?_
    intro j hj
    ring
  rw [hmul]
  refine MeasureTheory.integrable_finsetSum s ?_
  intro i hi
  refine MeasureTheory.integrable_finsetSum s ?_
  intro j hj
  exact (integrable_mul_hermiteNormalizedMulti (n := n) (α i) (α j)).const_mul (c i * c j)

lemma measurable_longCodeCanonicalGaussianPoly
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeRealFunc q R) :
    Measurable (longCodeCanonicalGaussianPoly (q := q) (R := R) d h) :=
  measurable_mooFiniteHermiteSum
    (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
    (s := Finset.univ)
    (α := longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d)
    (c := longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h)

lemma integrable_longCodeCanonicalGaussianPoly
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeRealFunc q R) :
    MeasureTheory.Integrable
      (longCodeCanonicalGaussianPoly (q := q) (R := R) d h)
      (MeasureTheory.Measure.pi
        (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
          ProbabilityTheory.gaussianReal 0 1)) :=
  integrable_mooFiniteHermiteSum
    (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
    (s := Finset.univ)
    (α := longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d)
    (c := longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h)

lemma integrable_sq_longCodeCanonicalGaussianPoly
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeRealFunc q R) :
    MeasureTheory.Integrable
      (fun x => (longCodeCanonicalGaussianPoly (q := q) (R := R) d h x) ^ 2)
      (MeasureTheory.Measure.pi
        (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
          ProbabilityTheory.gaussianReal 0 1)) :=
  integrable_sq_mooFiniteHermiteSum
    (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
    (s := Finset.univ)
    (α := longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d)
    (c := longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h)

lemma measurable_clampFunction_pi
    {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : Measurable f) :
    Measurable (Gaussian.clampFunction f) := by
  unfold Gaussian.clampFunction Gaussian.clamp01
  exact measurable_const.max (hf.min measurable_const)

lemma integrable_clampFunction_pi
    {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : Measurable f) :
    MeasureTheory.Integrable
      (Gaussian.clampFunction f)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  refine MeasureTheory.Integrable.of_bound (measurable_clampFunction_pi hf).aestronglyMeasurable 1 ?_
  refine Filter.Eventually.of_forall ?_
  intro x
  have hx := Gaussian.clampFunction_bounded f x
  have habs : |Gaussian.clampFunction f x| ≤ 1 := by
    rw [abs_le]
    constructor
    · linarith [hx.1]
    · exact hx.2
  simpa [Real.norm_eq_abs] using habs

lemma integrable_sub_clamp_longCodeCanonicalGaussianPoly
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeRealFunc q R) :
    MeasureTheory.Integrable
      (fun x =>
        longCodeCanonicalGaussianPoly (q := q) (R := R) d h x -
          Gaussian.clampFunction (longCodeCanonicalGaussianPoly (q := q) (R := R) d h) x)
      (MeasureTheory.Measure.pi
        (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
          ProbabilityTheory.gaussianReal 0 1)) := by
  exact (integrable_longCodeCanonicalGaussianPoly (q := q) (R := R) d h).sub
    (integrable_clampFunction_pi
      (measurable_longCodeCanonicalGaussianPoly (q := q) (R := R) d h))

lemma integrable_sq_sub_clamp_longCodeCanonicalGaussianPoly
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeRealFunc q R) :
    MeasureTheory.Integrable
      (fun x =>
        (longCodeCanonicalGaussianPoly (q := q) (R := R) d h x -
          Gaussian.clampFunction (longCodeCanonicalGaussianPoly (q := q) (R := R) d h) x) ^ 2)
      (MeasureTheory.Measure.pi
        (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
          ProbabilityTheory.gaussianReal 0 1)) := by
  let f := longCodeCanonicalGaussianPoly (q := q) (R := R) d h
  let γn :=
    MeasureTheory.Measure.pi
      (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
        ProbabilityTheory.gaussianReal 0 1)
  have hf_meas : Measurable f := measurable_longCodeCanonicalGaussianPoly (q := q) (R := R) d h
  have hf_sq_int : MeasureTheory.Integrable (fun x => (f x) ^ 2) γn :=
    integrable_sq_longCodeCanonicalGaussianPoly (q := q) (R := R) d h
  have hmeas :
      Measurable (fun x => (f x - Gaussian.clampFunction f x) ^ 2) := by
    exact (hf_meas.sub (measurable_clampFunction_pi hf_meas)).pow_const 2
  have hdom :
      MeasureTheory.Integrable (fun x => 2 * ((f x) ^ 2 + 1)) γn := by
    exact (hf_sq_int.add (MeasureTheory.integrable_const 1)).const_mul 2
  refine MeasureTheory.Integrable.mono' hdom hmeas.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall ?_
  · intro x
    have hclamp := Gaussian.clampFunction_bounded f x
    have habs_clamp : |Gaussian.clampFunction f x| ≤ 1 := by
      rw [abs_le]
      constructor
      · linarith [hclamp.1]
      · exact hclamp.2
    have hsub :
        |f x - Gaussian.clampFunction f x| ≤ |f x| + 1 := by
      calc
        |f x - Gaussian.clampFunction f x|
            = ‖f x + (-Gaussian.clampFunction f x)‖ := by
                rw [Real.norm_eq_abs]
                ring_nf
        _ ≤ ‖f x‖ + ‖-Gaussian.clampFunction f x‖ := norm_add_le _ _
        _ = |f x| + |Gaussian.clampFunction f x| := by
              rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
        _ ≤ |f x| + 1 := by linarith
    have hsquare :
        (f x - Gaussian.clampFunction f x) ^ 2 ≤ 2 * ((f x) ^ 2 + 1) := by
      have hsq1 : (f x - Gaussian.clampFunction f x) ^ 2 = |f x - Gaussian.clampFunction f x| ^ 2 := by
        rw [sq_abs]
      have hsq2 : |f x - Gaussian.clampFunction f x| ^ 2 ≤ (|f x| + 1) ^ 2 := by
        nlinarith [hsub, abs_nonneg (f x - Gaussian.clampFunction f x)]
      rw [hsq1]
      calc
        |f x - Gaussian.clampFunction f x| ^ 2 ≤ (|f x| + 1) ^ 2 := hsq2
        _ ≤ 2 * ((f x) ^ 2 + 1) := by
          have hle : (|f x| + 1) ^ 2 ≤ 2 * (|f x| ^ 2 + 1) := by
            nlinarith [sq_nonneg (|f x| - 1)]
          simpa [sq_abs] using hle
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f x - Gaussian.clampFunction f x))] using hsquare

/-- The canonical Gaussian polynomial `longCodeCanonicalGaussianPoly d h`, on
`longCodeCanonicalGaussianDim d` Gaussian coordinates, as a `MooGaussianWitness`. -/
def longCodeCanonicalGaussianWitness
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeRealFunc q R) :
    MooGaussianWitness where
  n := longCodeCanonicalGaussianDim (q := q) (R := R) d
  s := longCodeCanonicalGaussianPoly (q := q) (R := R) d h
  measurable := measurable_longCodeCanonicalGaussianPoly (q := q) (R := R) d h
  integrableClampDiff := integrable_sub_clamp_longCodeCanonicalGaussianPoly (q := q) (R := R) d h
  integrableClampDiffSq := integrable_sq_sub_clamp_longCodeCanonicalGaussianPoly (q := q) (R := R) d h

theorem longCodeCanonicalGaussianWitness_spec
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeRealFunc q R) :
    (longCodeCanonicalGaussianWitness (q := q) (R := R) d h).n =
      longCodeCanonicalGaussianDim (q := q) (R := R) d ∧
    (longCodeCanonicalGaussianWitness (q := q) (R := R) d h).s =
      longCodeCanonicalGaussianPoly (q := q) (R := R) d h := by
  constructor <;> rfl

theorem isMooUniformQaryCanonicalWitnessAt_of_explicit
    {q R : ℕ} [NeZero q] [NeZero R] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (W : MooGaussianWitness)
    (hW : W = longCodeCanonicalGaussianWitness (q := q) (R := R) d h) :
    IsMooUniformQaryCanonicalWitnessAt q ρ γ d h W := by
  subst hW
  constructor
  · rw [longCodeMean_smoothedLowDegreePart_eq_mean (q := q) (R := R) γ d h]
    simpa [longCodeCanonicalGaussianWitness] using
      gaussianMean_longCodeCanonicalGaussianPoly (q := q) (R := R) d h
  · simpa [longCodeCanonicalGaussianWitness] using
      (longCodeLowDegreeWeightedFourierMass_eq_gaussianNoiseStability_canonical
        (q := q) (R := R) ρ hρ d h).symm

theorem isMooUniformQaryCanonicalWitnessAt_longCodeCanonicalGaussianWitness
    {q R : ℕ} [NeZero q] [NeZero R] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    IsMooUniformQaryCanonicalWitnessAt q ρ γ d h
      (longCodeCanonicalGaussianWitness (q := q) (R := R) d h) := by
  apply isMooUniformQaryCanonicalWitnessAt_of_explicit (q := q) (R := R) ρ hρ γ d h
  rfl

/-- The proposition that, for every `γ ∈ (0, 1)`, degree `d` and `τ ∈ (0, 1/2)`, every
`[0, 1]`-valued `h` of mean `1/q` whose degree-`d` influences are all at most `τ` satisfies the
primitive invariance comparison `IsMooUniformQaryPrimitiveWitness` with the explicit witness
`longCodeCanonicalGaussianWitness d h`, so no existential choice of Gaussian witness remains. -/
def MooUniformQaryPrimitiveAtExplicitWitness
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      IsMooUniformQaryPrimitiveWitness q γ d τ h
        (longCodeCanonicalGaussianWitness (q := q) (R := R) d h)

/-- The primitive comparison for the explicit witness implies the exact canonical upgrade
`MooUniformQaryExactCanonicalUpgrade q ρ` for every `ρ ∈ [0, 1]`. -/
theorem mooUniformQaryExactCanonicalUpgrade_of_explicitWitness
    {q : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hexpl : MooUniformQaryPrimitiveAtExplicitWitness q) :
    MooUniformQaryExactCanonicalUpgrade q ρ := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf
  refine ⟨longCodeCanonicalGaussianWitness (q := q) (R := R) d h, ?_, ?_⟩
  · exact hexpl γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf
  · exact isMooUniformQaryCanonicalWitnessAt_longCodeCanonicalGaussianWitness
      (q := q) (R := R) ρ hρ γ d h

/-!
The explicit canonical witness realizes the low-degree weighted Fourier mass at fixed `ρ`
exactly, but that does not by itself control either the `(1 - γ)` stability term of the
invariance theorem or the full `longCodeInner h (longCodeNoise ρ h)` term, so neither comparison
is derived from it here.
-/

end

end
end UniqueGames
