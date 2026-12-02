import Gaussian.Perimeter.Boundary.NormalEnergy
import ForMathlib.MeasureTheory.BoundedDensityIntegrable

/-!
# Normal-energy calibration identities (Gaussian BV)

This file proves the algebraic identities that connect the Section 6 "normal variance energy"
to the (unnormalized) boundary normal mean vector.

The main expansion relates the integrated squared deviation from the mean
normal to the second moment and the squared norm of the mean.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

namespace BV

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

/-! ## Explicit dot product on `Fin n → ℝ` -/

/-- Explicit Euclidean dot product on `Fin n → ℝ`. -/
def l2Dot (v w : Rn(n)) : ℝ :=
  ∑ i : Fin n, v i * w i

lemma l2Dot_self (v : Rn(n)) : l2Dot (n := n) v v = ∑ i : Fin n, (v i) ^ 2 := by
  classical
  simp [l2Dot, pow_two, mul_assoc]

lemma l2Norm_sq (v : Rn(n)) :
    (l2Norm (n := n) v) ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
  classical
  have hS0 : 0 ≤ ∑ i : Fin n, (v i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  simp [l2Norm, Real.sq_sqrt hS0]

lemma l2Dot_self_eq_l2Norm_sq (v : Rn(n)) :
    l2Dot (n := n) v v = (l2Norm (n := n) v) ^ 2 := by
  simpa [l2Dot_self, l2Norm_sq]

/-! ## Energy expansion for the mean normal -/

/--
Energy expansion for the canonical mean normal.

Let `μ_A` be the Gaussian perimeter measure of `A` and `ν_A` its outward normal. Write
`m := ∫ ν_A dμ_A` and `M := μ_A(univ)` (as a real number). For `M > 0`, the normalized mean is
`a := (1/M) m` and the normal variance energy is `∫ ‖ν_A - a‖₂² dμ_A`.

This lemma expands that energy as:

`∫ ‖ν_A‖₂² dμ_A - (1/M) * ‖m‖₂²`.

This is the core calibration identity used to relate small energy to near-attainment of the
mean-normal norm.
-/
theorem gaussianNormalVarEnergy_eq_integral_l2Norm_sq_outwardNormal_sub
    (A : Set (Rn(n))) (hA_meas : MeasurableSet A) (hA : HasFiniteGaussianPerimeter (n := n) A)
    (hpos : 0 < gaussianPerimeterMass (n := n) A hA_meas hA) :
    gaussianNormalVarEnergy (n := n) A hA_meas hA =
      (∫ x, (l2Norm (n := n) (gaussianOutwardNormal (n := n) A hA_meas hA x)) ^ 2 ∂
          gaussianPerimeterMeasure (n := n) A hA_meas hA) -
        (1 / (gaussianPerimeterMass (n := n) A hA_meas hA).toReal) *
          (l2Norm (n := n) (gaussianNormalMeanVec (n := n) A hA_meas hA)) ^ 2 := by
  classical
  let μ : MeasureTheory.Measure (Rn(n)) := gaussianPerimeterMeasure (n := n) A hA_meas hA
  have hμ_fin : (gaussianPerimeterMass (n := n) A hA_meas hA) < ⊤ :=
    lt_top_iff_ne_top.2 (gaussianPerimeterMass_ne_top (n := n) (A := A) hA_meas hA)
  haveI : MeasureTheory.IsFiniteMeasure μ := ⟨by simpa [gaussianPerimeterMass, μ] using hμ_fin⟩
  have hμ_toReal_pos : 0 < (gaussianPerimeterMass (n := n) A hA_meas hA).toReal :=
    ENNReal.toReal_pos hpos.ne' (gaussianPerimeterMass_ne_top (n := n) (A := A) hA_meas hA)

  let ν : Rn(n) → Rn(n) := gaussianOutwardNormal (n := n) A hA_meas hA
  let M : ℝ := (gaussianPerimeterMass (n := n) A hA_meas hA).toReal
  let m : Rn(n) := gaussianNormalMeanVec (n := n) A hA_meas hA
  have hM_ne : M ≠ 0 := by linarith [hμ_toReal_pos]

  have hν_meas : MeasureTheory.AEStronglyMeasurable ν μ :=
    gaussianOutwardNormal_aestronglyMeasurable (n := n) (A := A) hA_meas hA

  have hνcoord_meas (i : Fin n) :
      MeasureTheory.AEStronglyMeasurable (fun x : Rn(n) => (ν x) i) μ :=
    (continuous_apply i).comp_aestronglyMeasurable hν_meas

  have hνcoord_int (i : Fin n) :
      MeasureTheory.Integrable (fun x : Rn(n) => (ν x) i) μ := by
    -- `|(ν x)i| ≤ ‖ν x‖₂ ≤ 1` a.e.
    have hbound : ∀ᵐ x : Rn(n) ∂μ, |(ν x) i| ≤ (1 : ℝ) := by
      filter_upwards [gaussianOutwardNormal_l2Norm_le_one_ae (n := n) (A := A) hA_meas hA] with x hx
      have hcoord : |(ν x) i| ≤ l2Norm (n := n) (ν x) :=
        abs_coord_le_l2Norm (n := n) (v := ν x) i
      have : |(ν x) i| ≤ 1 := le_trans hcoord hx
      exact this
    exact ForMathlib.MeasureTheory.integrable_of_ae_abs_le_const (μ := μ)
      (g := fun x : Rn(n) => (ν x) i) (C := (1 : ℝ)) (hνcoord_meas i) hbound

  have hνcoord_sq_int (i : Fin n) :
      MeasureTheory.Integrable (fun x : Rn(n) => ((ν x) i) ^ 2) μ := by
    have hmeas : MeasureTheory.AEStronglyMeasurable (fun x : Rn(n) => ((ν x) i) ^ 2) μ :=
      (hνcoord_meas i).pow 2
    have hbound : ∀ᵐ x : Rn(n) ∂μ, |((ν x) i) ^ 2| ≤ (1 : ℝ) := by
      filter_upwards [gaussianOutwardNormal_l2Norm_le_one_ae (n := n) (A := A) hA_meas hA] with x hx
      have hcoord : |(ν x) i| ≤ l2Norm (n := n) (ν x) :=
        abs_coord_le_l2Norm (n := n) (v := ν x) i
      have habs1 : |(ν x) i| ≤ 1 := le_trans hcoord hx
      have hsq : ((ν x) i) ^ 2 ≤ (1 : ℝ) := by
        have habs1' : |(ν x) i| ≤ |(1 : ℝ)| := by simpa using habs1
        have : ((ν x) i) ^ 2 ≤ (1 : ℝ) ^ 2 := (sq_le_sq.2 habs1')
        simpa [pow_two] using this
      have hnonneg : 0 ≤ ((ν x) i) ^ 2 := sq_nonneg _
      simpa [abs_of_nonneg hnonneg] using hsq
    exact ForMathlib.MeasureTheory.integrable_of_ae_abs_le_const (μ := μ)
      (g := fun x : Rn(n) => ((ν x) i) ^ 2) (C := (1 : ℝ)) hmeas hbound

  have hmean_coord (i : Fin n) :
      (gaussianNormalMean (n := n) A hA_meas hA) i = M⁻¹ * m i := by
    simp [gaussianNormalMean, gaussianPerimeterMass, gaussianNormalMeanVec, M, m, Pi.smul_apply, smul_eq_mul,
      one_div]

  -- Step 1: rewrite the energy integral as a sum over coordinates.
  have hdev_sq (x : Rn(n)) :
      (l2Norm (n := n) (gaussianNormalDeviation (n := n) A hA_meas hA x)) ^ 2 =
        ∑ i : Fin n, ((ν x) i - M⁻¹ * m i) ^ 2 := by
    have hS0 : 0 ≤ ∑ i : Fin n, ((ν x) i - M⁻¹ * m i) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    -- `l2Norm` is `sqrt` of a sum of squares, so squaring cancels.
    have : Real.sqrt (∑ i : Fin n, ((ν x) i - M⁻¹ * m i) ^ 2) ^ 2 =
        ∑ i : Fin n, ((ν x) i - M⁻¹ * m i) ^ 2 := by
      simpa [pow_two] using (Real.sq_sqrt hS0)
    -- Rewrite the left side as `l2Norm (...) ^ 2`.
    simpa [gaussianNormalDeviation, ν, hmean_coord, l2Norm, pow_two] using this

  have hInt_sum :
      (∫ x, (l2Norm (n := n) (gaussianNormalDeviation (n := n) A hA_meas hA x)) ^ 2 ∂μ) =
        ∑ i : Fin n, ∫ x, ((ν x) i - M⁻¹ * m i) ^ 2 ∂μ := by
    -- integrability: each term is bounded by `4`.
    have hterm_int : ∀ i : Fin n, MeasureTheory.Integrable (fun x : Rn(n) => ((ν x) i - M⁻¹ * m i) ^ 2) μ := by
      intro i
      have hmeas :
          MeasureTheory.AEStronglyMeasurable (fun x : Rn(n) => ((ν x) i - M⁻¹ * m i) ^ 2) μ :=
        ((hνcoord_meas i).sub (MeasureTheory.aestronglyMeasurable_const : MeasureTheory.AEStronglyMeasurable (fun _x : Rn(n) => M⁻¹ * m i) μ)).pow 2
      have hbound :
          ∀ᵐ x : Rn(n) ∂μ, |((ν x) i - M⁻¹ * m i) ^ 2| ≤ (4 : ℝ) := by
        -- `|(ν_i - c)| ≤ |ν_i| + |c| ≤ 1 + |c|`, and `|c| ≤ 1` since `‖mean‖ ≤ 1`.
        have hmean_le1 :
            l2Norm (n := n) (gaussianNormalMean (n := n) A hA_meas hA) ≤ 1 :=
          l2Norm_gaussianNormalMean_le_one (n := n) (A := A) hA_meas hA (by simpa [gaussianPerimeterMass] using hpos)
        have hcoord_mean : |(gaussianNormalMean (n := n) A hA_meas hA) i| ≤ 1 := by
          have : |(gaussianNormalMean (n := n) A hA_meas hA) i| ≤ l2Norm (n := n) (gaussianNormalMean (n := n) A hA_meas hA) :=
            abs_coord_le_l2Norm (n := n) (v := gaussianNormalMean (n := n) A hA_meas hA) i
          exact le_trans this hmean_le1
        filter_upwards [gaussianOutwardNormal_l2Norm_le_one_ae (n := n) (A := A) hA_meas hA] with x hx
        have hcoord : |(ν x) i| ≤ 1 := le_trans (abs_coord_le_l2Norm (n := n) (v := ν x) i) hx
        have hsum : |(ν x) i - (gaussianNormalMean (n := n) A hA_meas hA) i| ≤ 2 := by
          have : |(ν x) i - (gaussianNormalMean (n := n) A hA_meas hA) i| ≤
              |(ν x) i| + |(gaussianNormalMean (n := n) A hA_meas hA) i| := by
            simpa [sub_eq_add_neg, abs_neg] using
              (abs_add_le ((ν x) i) (-(gaussianNormalMean (n := n) A hA_meas hA i)))
          have : |(ν x) i - (gaussianNormalMean (n := n) A hA_meas hA) i| ≤ 1 + 1 :=
            this.trans (add_le_add hcoord hcoord_mean)
          linarith
        have hsq : ((ν x) i - (gaussianNormalMean (n := n) A hA_meas hA) i) ^ 2 ≤ 4 := by
          have hsum' : |(ν x) i - (gaussianNormalMean (n := n) A hA_meas hA) i| ≤ |(2 : ℝ)| := by
            simpa using hsum
          have : ((ν x) i - (gaussianNormalMean (n := n) A hA_meas hA) i) ^ 2 ≤ (2 : ℝ) ^ 2 :=
            (sq_le_sq.2 hsum')
          nlinarith [this]
        have hnonneg : 0 ≤ ((ν x) i - (gaussianNormalMean (n := n) A hA_meas hA) i) ^ 2 := sq_nonneg _
        -- rewrite the constant mean coordinate to `(1/M)*m i`
        have hrew : (ν x) i - M⁻¹ * m i = (ν x) i - (gaussianNormalMean (n := n) A hA_meas hA) i := by
          simp [hmean_coord]
        simpa [hrew, abs_of_nonneg hnonneg] using hsq
      exact ForMathlib.MeasureTheory.integrable_of_ae_abs_le_const (μ := μ)
        (g := fun x : Rn(n) => ((ν x) i - M⁻¹ * m i) ^ 2) (C := (4 : ℝ)) hmeas hbound
    have hsum_int :
        MeasureTheory.Integrable (fun x : Rn(n) => ∑ i : Fin n, ((ν x) i - M⁻¹ * m i) ^ 2) μ := by
      simpa using
        (MeasureTheory.integrable_finsetSum (s := (Finset.univ : Finset (Fin n)))
          (f := fun i x => ((ν x) i - M⁻¹ * m i) ^ 2)
          (fun i _ => hterm_int i))
    calc
      (∫ x, (l2Norm (n := n) (gaussianNormalDeviation (n := n) A hA_meas hA x)) ^ 2 ∂μ)
          = ∫ x, (∑ i : Fin n, ((ν x) i - M⁻¹ * m i) ^ 2) ∂μ := by
              refine MeasureTheory.integral_congr_ae ?_
              refine Filter.Eventually.of_forall ?_
              intro x
              simpa [hdev_sq x]
      _ = ∑ i : Fin n, ∫ x, ((ν x) i - M⁻¹ * m i) ^ 2 ∂μ := by
            simpa using
              (MeasureTheory.integral_finsetSum (s := (Finset.univ : Finset (Fin n)))
                (f := fun i x => ((ν x) i - M⁻¹ * m i) ^ 2)
                (fun i _ => hterm_int i))

  -- Step 2: expand each coordinate integral and sum.
  have hμ_univ : (μ Set.univ).toReal = M := by
    simp [μ, gaussianPerimeterMass, gaussianPerimeterMeasure, gaussianPerimeterMass, M]

  have hcoord_eval (i : Fin n) :
      (∫ x, (ν x) i ∂μ) = m i := by
    simp [gaussianNormalMeanVec, μ, ν, m, integralVec]

  have hcoord_sq :
      ∑ i : Fin n, (m i) ^ 2 = (l2Norm (n := n) m) ^ 2 := by
    simpa [l2Norm_sq] using (l2Norm_sq (n := n) m).symm

  -- Now compute the energy.
  unfold gaussianNormalVarEnergy
  have hcalc :
      (∫ x, (l2Norm (n := n) (gaussianNormalDeviation (n := n) A hA_meas hA x)) ^ 2 ∂μ) =
        (∫ x, (l2Norm (n := n) (ν x)) ^ 2 ∂μ) - M⁻¹ * (l2Norm (n := n) m) ^ 2 := by
    -- Use the coordinate sum expression and `ring` inside the finset sum.
    calc
      (∫ x, (l2Norm (n := n) (gaussianNormalDeviation (n := n) A hA_meas hA x)) ^ 2 ∂μ)
          = ∑ i : Fin n, ∫ x, ((ν x) i - M⁻¹ * m i) ^ 2 ∂μ := hInt_sum
      _ = ∑ i : Fin n,
            ((∫ x, ((ν x) i) ^ 2 ∂μ) -
              2 * (M⁻¹ * m i) * (∫ x, (ν x) i ∂μ) +
              ((M⁻¹ * m i) ^ 2) * (μ Set.univ).toReal) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        -- Expand `(a-c)^2` and integrate.
        have hpow :
            (fun x : Rn(n) => ((ν x) i - M⁻¹ * m i) ^ 2) =
              fun x : Rn(n) => ((ν x) i) ^ 2 -
                2 * (M⁻¹ * m i) * (ν x) i + ((M⁻¹ * m i) ^ 2) := by
          funext x
          ring
        have hInt_a : MeasureTheory.Integrable (fun x : Rn(n) => ((ν x) i) ^ 2) μ := hνcoord_sq_int i
        have hInt_b : MeasureTheory.Integrable (fun x : Rn(n) => 2 * (M⁻¹ * m i) * (ν x) i) μ :=
          (hνcoord_int i).const_mul (2 * (M⁻¹ * m i))
        have hInt_c : MeasureTheory.Integrable (fun _x : Rn(n) => ((M⁻¹ * m i) ^ 2 : ℝ)) μ :=
          MeasureTheory.integrable_const _
        -- Integrate termwise.
        calc
          (∫ x, ((ν x) i - M⁻¹ * m i) ^ 2 ∂μ)
              = ∫ x, (((ν x) i) ^ 2 - 2 * (M⁻¹ * m i) * (ν x) i + ((M⁻¹ * m i) ^ 2)) ∂μ := by
                    simp [hpow]
          _ = (∫ x, ((ν x) i) ^ 2 ∂μ) -
                (∫ x, 2 * (M⁻¹ * m i) * (ν x) i ∂μ) +
                (∫ _x : Rn(n), ((M⁻¹ * m i) ^ 2 : ℝ) ∂μ) := by
                  have hInt_ab :
                      MeasureTheory.Integrable
                        (fun x : Rn(n) => ((ν x) i) ^ 2 - 2 * (M⁻¹ * m i) * (ν x) i) μ :=
                    hInt_a.sub hInt_b
                  calc
                    (∫ x, ((ν x) i) ^ 2 - 2 * (M⁻¹ * m i) * (ν x) i + ((M⁻¹ * m i) ^ 2) ∂μ) =
                        (∫ x, (((ν x) i) ^ 2 - 2 * (M⁻¹ * m i) * (ν x) i) ∂μ) +
                          (∫ _x : Rn(n), ((M⁻¹ * m i) ^ 2 : ℝ) ∂μ) := by
                          simpa [add_assoc] using (MeasureTheory.integral_add (μ := μ) hInt_ab hInt_c)
                    _ =
                        ((∫ x, ((ν x) i) ^ 2 ∂μ) - (∫ x, 2 * (M⁻¹ * m i) * (ν x) i ∂μ)) +
                          (∫ _x : Rn(n), ((M⁻¹ * m i) ^ 2 : ℝ) ∂μ) := by
                          simp [MeasureTheory.integral_sub hInt_a hInt_b]
                    _ = (∫ x, ((ν x) i) ^ 2 ∂μ) -
                          (∫ x, 2 * (M⁻¹ * m i) * (ν x) i ∂μ) +
                          (∫ _x : Rn(n), ((M⁻¹ * m i) ^ 2 : ℝ) ∂μ) := by
                          simp [sub_eq_add_neg, add_assoc]
          _ = (∫ x, ((ν x) i) ^ 2 ∂μ) -
                2 * (M⁻¹ * m i) * (∫ x, (ν x) i ∂μ) +
                ((M⁻¹ * m i) ^ 2) * (μ Set.univ).toReal := by
                  -- Pull constants out.
                  have hμuniv_ne : μ Set.univ ≠ ⊤ := by
                    simpa using (MeasureTheory.measure_univ_lt_top.ne (μ := μ))
                  have hconst1 :
                      (∫ x : Rn(n), 2 * (M⁻¹ * (m i * (ν x) i)) ∂μ) =
                        2 * (M⁻¹ * (m i * ∫ x : Rn(n), (ν x) i ∂μ)) := by
                    have hrew :
                        (fun x : Rn(n) => 2 * (M⁻¹ * (m i * (ν x) i))) =
                          fun x : Rn(n) => (2 * (M⁻¹ * m i)) * ((ν x) i) := by
                      funext x
                      ring
                    calc
                      (∫ x : Rn(n), 2 * (M⁻¹ * (m i * (ν x) i)) ∂μ) =
                          ∫ x : Rn(n), (2 * (M⁻¹ * m i)) * ((ν x) i) ∂μ := by
                            simp [hrew]
                      _ = (2 * (M⁻¹ * m i)) * (∫ x : Rn(n), (ν x) i ∂μ) := by
                            simpa using
                              (MeasureTheory.integral_const_mul (μ := μ) (r := (2 * (M⁻¹ * m i)))
                                (f := fun x : Rn(n) => (ν x) i))
                      _ = 2 * (M⁻¹ * (m i * ∫ x : Rn(n), (ν x) i ∂μ)) := by
                            ring
                  have hconst2 :
                      (∫ _x : Rn(n), ((M⁻¹ * m i) ^ 2 : ℝ) ∂μ) =
                        ((M⁻¹ * m i) ^ 2) * (μ Set.univ).toReal := by
                    have :
                        (∫ _x : Rn(n), ((M⁻¹ * m i) ^ 2 : ℝ) ∂μ) =
                          (μ.real Set.univ) * ((M⁻¹ * m i) ^ 2) := by
                      simp [MeasureTheory.integral_const, hμuniv_ne]
                    -- Rewrite `μ.real univ` to `toReal` and commute the multiplication.
                    simpa [MeasureTheory.Measure.real, mul_assoc, mul_left_comm, mul_comm] using this
                  -- Combine.
                  -- Note: we keep the `sub` as `+ (- ...)` to use the integral lemmas directly.
                  -- Use the exact `hconst1` shape to avoid commutativity rewriting inside `simp`.
                  simp [sub_eq_add_neg, hconst1, hconst2, MeasureTheory.Measure.real, mul_assoc]
      _ = (∑ i : Fin n, (∫ x, ((ν x) i) ^ 2 ∂μ)) -
            M⁻¹ * (∑ i : Fin n, (m i) ^ 2) := by
        -- Simplify the middle and last terms using `hcoord_eval` and `μ univ = M`.
        have hμuniv' : (μ Set.univ).toReal = M := by
          simpa [hμ_univ]
        have hMM : M * (M⁻¹ * M⁻¹) = (M⁻¹ : ℝ) := by
          field_simp [hM_ne]
        -- Rewrite the constants and collect the `m i ^ 2` terms.
        have hsum1 :
            (∑ i : Fin n,
                ((∫ x, ν x i ^ 2 ∂μ) -
                    2 * (M⁻¹ * m i) * (∫ x, ν x i ∂μ) + ((M⁻¹ * m i) ^ 2) * (μ Set.univ).toReal)) =
              (∑ i : Fin n, (∫ x, ν x i ^ 2 ∂μ)) -
                M⁻¹ * (∑ i : Fin n, (m i) ^ 2) := by
          -- Substitute `∫ ν_i = m_i` and `μ univ = M`, then simplify the constants.
          have hsum_mul :
              (∑ i : Fin n, (m i) ^ 2 * M⁻¹) = M⁻¹ * (∑ i : Fin n, (m i) ^ 2) := by
            -- `∑ (m_i^2 * M⁻¹) = ∑ (M⁻¹ * m_i^2) = M⁻¹ * ∑ m_i^2`.
            have :
                (∑ i : Fin n, M⁻¹ * (m i) ^ 2) = M⁻¹ * (∑ i : Fin n, (m i) ^ 2) := by
              simpa using
                (Finset.mul_sum (a := M⁻¹) (s := (Finset.univ : Finset (Fin n)))
                  (f := fun i : Fin n => (m i) ^ 2)).symm
            simpa [mul_assoc, mul_left_comm, mul_comm] using this
          calc
            (∑ i : Fin n,
                ((∫ x, ν x i ^ 2 ∂μ) -
                    2 * (M⁻¹ * m i) * (∫ x, ν x i ∂μ) + ((M⁻¹ * m i) ^ 2) * (μ Set.univ).toReal)) =
                ∑ i : Fin n,
                  ((∫ x, ν x i ^ 2 ∂μ) -
                    2 * (M⁻¹ * m i) * (m i) + ((M⁻¹ * m i) ^ 2) * M) := by
                      simp [hcoord_eval, hμuniv']
            _ = ∑ i : Fin n, ((∫ x, ν x i ^ 2 ∂μ) - (m i) ^ 2 * M⁻¹) := by
                  refine Finset.sum_congr rfl ?_
                  intro i hi
                  have hquad : ((M⁻¹ * m i) ^ 2) * M = (m i) ^ 2 * M⁻¹ := by
                    -- Use commutativity to put `M` next to the two `M⁻¹` factors, then apply `hMM`.
                    simp [pow_two, mul_assoc, mul_left_comm, mul_comm, hMM]
                  -- Now it's just arithmetic in a commutative ring.
                  calc
                    (∫ x, ν x i ^ 2 ∂μ) - 2 * (M⁻¹ * m i) * m i + ((M⁻¹ * m i) ^ 2) * M =
                        (∫ x, ν x i ^ 2 ∂μ) - 2 * (M⁻¹ * m i) * m i + (m i) ^ 2 * M⁻¹ := by
                          simp [hquad]
                    _ = (∫ x, ν x i ^ 2 ∂μ) - (m i) ^ 2 * M⁻¹ := by
                          ring
            _ = (∑ i : Fin n, (∫ x, ν x i ^ 2 ∂μ)) - (∑ i : Fin n, (m i) ^ 2 * M⁻¹) := by
                  simpa [Finset.sum_sub_distrib]
            _ = (∑ i : Fin n, (∫ x, ν x i ^ 2 ∂μ)) - (M⁻¹ * (∑ i : Fin n, (m i) ^ 2)) := by
                  simp [hsum_mul]
            _ = (∑ i : Fin n, (∫ x, ν x i ^ 2 ∂μ)) - M⁻¹ * (∑ i : Fin n, (m i) ^ 2) := by
                  simp [mul_assoc]
        simpa using hsum1
      _ = (∫ x, (l2Norm (n := n) (ν x)) ^ 2 ∂μ) - M⁻¹ * (l2Norm (n := n) m) ^ 2 := by
        -- Convert `∑ ∫ (ν_i^2)` back to `∫ ‖ν‖₂^2` and `∑ m_i^2` back to `‖m‖₂^2`.
        have hνint :
            (∫ x, (l2Norm (n := n) (ν x)) ^ 2 ∂μ) = ∑ i : Fin n, ∫ x, ((ν x) i) ^ 2 ∂μ := by
          -- pointwise `‖ν x‖₂^2 = ∑ (ν_i)^2`
          have hpoint : (fun x : Rn(n) => (l2Norm (n := n) (ν x)) ^ 2) = fun x =>
              ∑ i : Fin n, ((ν x) i) ^ 2 := by
            funext x
            simpa [l2Norm_sq] using (l2Norm_sq (n := n) (ν x))
          -- Integrate, pushing sum out.
          have hint : MeasureTheory.Integrable (fun x : Rn(n) => (l2Norm (n := n) (ν x)) ^ 2) μ := by
            have hmeas0 : MeasureTheory.AEStronglyMeasurable (fun x : Rn(n) => l2Norm (n := n) (ν x)) μ :=
              (continuous_l2Norm (n := n)).comp_aestronglyMeasurable hν_meas
            have hmeas : MeasureTheory.AEStronglyMeasurable (fun x : Rn(n) => (l2Norm (n := n) (ν x)) ^ 2) μ :=
              MeasureTheory.AEStronglyMeasurable.pow hmeas0 2
            have hbound :
                ∀ᵐ x : Rn(n) ∂μ, |(l2Norm (n := n) (ν x)) ^ 2| ≤ (1 : ℝ) := by
              filter_upwards [gaussianOutwardNormal_l2Norm_le_one_ae (n := n) (A := A) hA_meas hA] with x hx
              have hx0 : 0 ≤ l2Norm (n := n) (ν x) := l2Norm_nonneg (n := n) _
              have hsq : (l2Norm (n := n) (ν x)) ^ 2 ≤ 1 := by nlinarith [hx, hx0]
              have hnonneg : 0 ≤ (l2Norm (n := n) (ν x)) ^ 2 := sq_nonneg _
              simpa [abs_of_nonneg hnonneg] using hsq
            exact ForMathlib.MeasureTheory.integrable_of_ae_abs_le_const (μ := μ)
              (g := fun x : Rn(n) => (l2Norm (n := n) (ν x)) ^ 2) (C := (1 : ℝ)) hmeas hbound
          -- Integrate and push sum out.
          have hterm_int : ∀ i : Fin n, MeasureTheory.Integrable (fun x : Rn(n) => ((ν x) i) ^ 2) μ := hνcoord_sq_int
          calc
            (∫ x, (l2Norm (n := n) (ν x)) ^ 2 ∂μ)
                = ∫ x, (∑ i : Fin n, ((ν x) i) ^ 2) ∂μ := by simp [hpoint]
            _ = ∑ i : Fin n, ∫ x, ((ν x) i) ^ 2 ∂μ := by
                  simpa using
                    (MeasureTheory.integral_finsetSum (s := (Finset.univ : Finset (Fin n)))
                      (f := fun i x => ((ν x) i) ^ 2) (fun i _ => hterm_int i))
        simp [hνint, hcoord_sq]
  -- Conclude in the file's notation.
  have hν_rewrite :
      (∫ x, (l2Norm (n := n) (ν x)) ^ 2 ∂μ) =
        ∫ x, (l2Norm (n := n) (gaussianOutwardNormal (n := n) A hA_meas hA x)) ^ 2 ∂
          gaussianPerimeterMeasure (n := n) A hA_meas hA := by
    rfl
  have hm_rewrite :
      (l2Norm (n := n) m) ^ 2 = (l2Norm (n := n) (gaussianNormalMeanVec (n := n) A hA_meas hA)) ^ 2 := by
    rfl
  simp [μ, ν, M, m, gaussianPerimeterMass, hν_rewrite, hm_rewrite, hcalc, sub_eq_add_neg, mul_assoc, mul_left_comm, mul_comm]

end BV

end

end Gaussian
