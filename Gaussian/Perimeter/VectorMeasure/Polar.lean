import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import ForMathlib.MeasureTheory.BoundedDensityIntegrable
import ForMathlib.MeasureTheory.SignedMeasure.TotalVariationDominated
import ForMathlib.MeasureTheory.SignedMeasure.RnDerivDominated
import Gaussian.Perimeter.VectorMeasure.Coord
import Gaussian.Perimeter.VectorMeasure.Variation
import Gaussian.Perimeter.L2

/-!
# Polar decomposition for finite-dimensional vector measures

Let `v : VectorMeasure α (Fin n → ℝ)` have finite total variation
`μ := VectorVariation.totalVariation v`. Then `v = μ.withDensityᵥ ν` for an a.e. strongly
measurable density `ν : α → (Fin n → ℝ)` built from the Radon–Nikodym derivatives of the
coordinate signed measures. This gives the perimeter measure and outward normal of a set of
finite Gaussian perimeter.

## Main results

* `exists_withDensityᵥ_eq_totalVariation`: the decomposition with the sup-norm bound `‖ν‖ ≤ 1` a.e.;
* `exists_withDensityᵥ_eq_totalVariation_l2Norm_le_one`: the decomposition with `l2Norm ν ≤ 1` a.e.;
* `ae_l2Norm_eq_one_of_exists_withDensityᵥ_eq_totalVariation_l2Norm_le_one`: for that density,
  `l2Norm ν = 1` a.e.;
* `exists_withDensityᵥ_eq_totalVariation_l2Norm_le_sqrt_card`: the coarser bound
  `l2Norm ν ≤ √n` a.e., from the sup-norm bound.
-/

namespace Gaussian

open _root_.MeasureTheory

noncomputable section

namespace VectorVariation
open ForMathlib

variable {α : Type*} [MeasurableSpace α]
variable {n : ℕ}

open scoped BigOperators

/-- The `i`-th coordinate signed measure of a vector measure `v : VectorMeasure α (Fin n → ℝ)`. -/
def coordSignedMeasure (v : MeasureTheory.VectorMeasure α (Fin n → ℝ)) (i : Fin n) :
    MeasureTheory.SignedMeasure α where
  measureOf' s := v s i
  empty' := by
    simp only [MeasureTheory.VectorMeasure.empty, Pi.zero_apply]
  not_measurable' := by
    intro s hs
    simpa using congrArg (fun w => w i) (v.not_measurable hs)
  m_iUnion' := by
    intro f hf₁ hf₂
    -- `VectorMeasure` σ-additivity is pointwise in `Fin n → ℝ`; take the `i`-th coordinate.
    have h := v.m_iUnion hf₁ hf₂
    simpa using ((Pi.hasSum).1 h i)

@[simp] lemma coordSignedMeasure_apply (v : MeasureTheory.VectorMeasure α (Fin n → ℝ)) (i : Fin n)
    (s : Set α) :
    coordSignedMeasure (n := n) v i s = v s i := rfl

@[simp] lemma coordSignedMeasure_ofCoordSignedMeasures (s : Fin n → MeasureTheory.SignedMeasure α) (i : Fin n) :
    coordSignedMeasure (n := n) (VectorMeasure.ofCoordSignedMeasures (n := n) s) i = s i := by
  ext t ht
  simp [coordSignedMeasure, VectorMeasure.ofCoordSignedMeasures_apply]

/-- A signed measure obtained by applying a fixed direction `w` to a vector measure:
`s ↦ ⟪v s, w⟫ = ∑ i, v s i * w i`. -/
def directionSignedMeasure (v : MeasureTheory.VectorMeasure α (Fin n → ℝ)) (w : Fin n → ℝ) :
    MeasureTheory.SignedMeasure α :=
  ∑ i : Fin n, (w i) • coordSignedMeasure (n := n) v i

@[simp] lemma directionSignedMeasure_apply
    (v : MeasureTheory.VectorMeasure α (Fin n → ℝ)) (w : Fin n → ℝ) (s : Set α) :
    directionSignedMeasure (n := n) v w s = ∑ i : Fin n, (v s i) * (w i) := by
  classical
  -- Evaluate the `Finset` sum of signed measures pointwise on `s` using an `AddMonoidHom`.
  let eval : MeasureTheory.SignedMeasure α →+ ℝ :=
    { toFun := fun sm => sm s
      map_zero' := by simp
      map_add' := by intro a b; simp }
  have hsum :
      eval (directionSignedMeasure (n := n) v w) =
        (Finset.univ : Finset (Fin n)).sum
          (fun i : Fin n => eval ((w i) • coordSignedMeasure (n := n) v i)) := by
    simp only [directionSignedMeasure, map_sum]
  simpa [eval, coordSignedMeasure_apply, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hsum

theorem directionSignedMeasure_totalVariation_le_totalVariation
    (v : MeasureTheory.VectorMeasure α (Fin n → ℝ)) (w : Fin n → ℝ) (hw : l2Norm (n := n) w ≤ 1) :
    (directionSignedMeasure (n := n) v w).totalVariation ≤ totalVariation (n := n) v := by
  classical
  -- Use domination on measurable sets coming from `ofReal_abs_sum_apply_mul_le_totalVariation`.
  refine ForMathlib.SignedMeasure.totalVariation_le_of_forall_abs_le
    (s := directionSignedMeasure (n := n) v w) (μ := totalVariation (n := n) v) ?_
  intro s hs
  simpa [directionSignedMeasure_apply, mul_comm, mul_left_comm, mul_assoc] using
    (Gaussian.VectorVariation.ofReal_abs_sum_apply_mul_le_totalVariation (n := n) (v := v) (s := s)
      hs (w := w) hw)

/-- For `μ := |v|`, the RN derivative of the “directional signed measure” `⟪v, w⟫` equals the dot
product of the coordinate RN derivatives. This is the linearity step needed to convert domination
of directional signed measures into pointwise bounds on the polar density. -/
theorem directionSignedMeasure_rnDeriv_eq_sum_mul_rnDeriv_coordSignedMeasure
    (v : MeasureTheory.VectorMeasure α (Fin n → ℝ)) (w : Fin n → ℝ)
    [MeasureTheory.IsFiniteMeasure (totalVariation (n := n) v)] :
    (directionSignedMeasure (n := n) v w).rnDeriv (totalVariation (n := n) v) =ᵐ[
        totalVariation (n := n) v]
      fun x => ∑ i : Fin n, (w i) * (coordSignedMeasure (n := n) v i).rnDeriv
        (totalVariation (n := n) v) x := by
  classical
  let μ : MeasureTheory.Measure α := totalVariation (n := n) v
  have : MeasureTheory.SigmaFinite μ := by infer_instance
  -- Prove the statement for an arbitrary `Finset`, then specialize to `univ`.
  have hfinset :
      ∀ S : Finset (Fin n),
        ((S.sum fun i => (w i) • coordSignedMeasure (n := n) v i).rnDeriv μ) =ᵐ[μ]
          fun x =>
            S.sum fun i =>
              (w i) * (coordSignedMeasure (n := n) v i).rnDeriv μ x := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · -- Base case: the RN derivative of the zero signed measure is a.e. zero.
      have hμ0 : (0 : MeasureTheory.Measure α).rnDeriv μ =ᵐ[μ] 0 := by
        simp only [MeasureTheory.Measure.rnDeriv_eq_zero, MeasureTheory.Measure.MutuallySingular.zero_left]
      -- Unfold `SignedMeasure.rnDeriv` and use the measure-level fact on both Jordan parts.
      filter_upwards [hμ0] with x hx
      simp [MeasureTheory.SignedMeasure.rnDeriv_def,
        MeasureTheory.SignedMeasure.toJordanDecomposition_zero, hx]
    · intro a S haS ih
      -- Expand `sum_insert` and use linearity of `rnDeriv`.
      have hadd :
          (( (w a) • coordSignedMeasure (n := n) v a) +
              (S.sum fun i => (w i) • coordSignedMeasure (n := n) v i)).rnDeriv μ =ᵐ[μ]
            (( (w a) • coordSignedMeasure (n := n) v a).rnDeriv μ) +
              ((S.sum fun i => (w i) • coordSignedMeasure (n := n) v i).rnDeriv μ) := by
        simpa using
          (MeasureTheory.SignedMeasure.rnDeriv_add
            (s := (w a) • coordSignedMeasure (n := n) v a)
            (t := S.sum fun i => (w i) • coordSignedMeasure (n := n) v i)
            (μ := μ))
      have hsmul :
          ((w a) • coordSignedMeasure (n := n) v a).rnDeriv μ =ᵐ[μ]
            fun x => (w a) * (coordSignedMeasure (n := n) v a).rnDeriv μ x := by
        change ((w a) • coordSignedMeasure (n := n) v a).rnDeriv μ =ᵐ[μ]
          (w a) • (coordSignedMeasure (n := n) v a).rnDeriv μ
        exact MeasureTheory.SignedMeasure.rnDeriv_smul
          (s := coordSignedMeasure (n := n) v a) (μ := μ) (r := w a)
      have hins :
          ((insert a S).sum fun i => (w i) • coordSignedMeasure (n := n) v i).rnDeriv μ =ᵐ[μ]
            fun x =>
              (w a) * (coordSignedMeasure (n := n) v a).rnDeriv μ x +
                S.sum fun i => (w i) * (coordSignedMeasure (n := n) v i).rnDeriv μ x := by
        simp [Finset.sum_insert, haS]
        filter_upwards [hadd, hsmul, ih] with x hxadd hxsmul hix
        simp only [hxadd, Pi.add_apply, hxsmul, hix]
      filter_upwards [hins] with x hx
      simpa [Finset.sum_insert, haS, add_comm, add_left_comm, add_assoc] using hx
  simpa [μ, directionSignedMeasure] using hfinset (Finset.univ : Finset (Fin n))

theorem coordSignedMeasure_totalVariation_le_totalVariation
    (v : MeasureTheory.VectorMeasure α (Fin n → ℝ)) (i : Fin n) :
    (coordSignedMeasure (n := n) v i).totalVariation ≤ totalVariation (n := n) v := by
  classical
  -- It suffices to show that `μ := |v|` dominates the set function `t ↦ |(coord i) t|`.
  -- Then `|(coord i)| ≤ μ` by minimality of total variation.
  let μ : MeasureTheory.Measure α := totalVariation (n := n) v
  have hdom :
      ∀ t : Set α, MeasurableSet t → ENNReal.ofReal |(coordSignedMeasure (n := n) v i) t| ≤ μ t := by
    intro t ht
    -- Bound `|v t i|` by the ℓ2 norm `sqrt (∑ j, (v t j)^2)`.
    have hle_real : |v t i| ≤ Real.sqrt (∑ j : Fin n, (v t j) ^ 2) := by
      have hsq :
          (v t i) ^ 2 ≤ ∑ j : Fin n, (v t j) ^ 2 := by
        simpa using (Finset.single_le_sum (fun _ _ => sq_nonneg _) (by simp))
      simpa using (Real.abs_le_sqrt hsq)
    -- Lift to `ENNReal` and compare with `μ t` using `normVec_le_totalVariation`.
    have hle_enn :
        ENNReal.ofReal |v t i| ≤ ENNReal.ofReal (Real.sqrt (∑ j : Fin n, (v t j) ^ 2)) := by
      exact ENNReal.ofReal_le_ofReal hle_real
    have htv :
        ENNReal.ofReal (Real.sqrt (∑ j : Fin n, (v t j) ^ 2)) ≤ μ t := by
      simpa [μ] using (normVec_le_totalVariation (n := n) v ht)
    simpa [coordSignedMeasure_apply, μ] using hle_enn.trans htv
  simpa [μ] using
    (ForMathlib.SignedMeasure.totalVariation_le_of_forall_abs_le (α := α)
      (s := coordSignedMeasure (n := n) v i) (μ := μ) hdom)

/-- Polar decomposition for finite-dimensional vector measures with the sup-norm bound: if `v` has
finite total variation, there is an a.e. strongly measurable `ν` with `‖ν‖ ≤ 1` a.e. (sup norm)
and `v = (totalVariation v).withDensityᵥ ν`. -/
theorem exists_withDensityᵥ_eq_totalVariation
    (v : MeasureTheory.VectorMeasure α (Fin n → ℝ))
    [MeasureTheory.IsFiniteMeasure (totalVariation (n := n) v)] :
    ∃ ν : α → (Fin n → ℝ),
      MeasureTheory.AEStronglyMeasurable ν (totalVariation (n := n) v) ∧
        (∀ᵐ x ∂(totalVariation (n := n) v), ‖ν x‖ ≤ 1) ∧
        (totalVariation (n := n) v).withDensityᵥ ν = v := by
  classical
  let μ : MeasureTheory.Measure α := totalVariation (n := n) v
  let : MeasureTheory.SigmaFinite μ := by
    infer_instance
  -- Define the density vector from coordinate RN derivatives.
  let ν : α → (Fin n → ℝ) := fun x i => (coordSignedMeasure (n := n) v i).rnDeriv μ x
  have hν_meas : MeasureTheory.AEStronglyMeasurable ν μ := by
    have hmeas : Measurable ν := by
      refine measurable_pi_iff.2 ?_
      intro i
      exact MeasureTheory.SignedMeasure.measurable_rnDeriv (coordSignedMeasure (n := n) v i) μ
    exact hmeas.aestronglyMeasurable
  have hν_norm : (∀ᵐ x ∂μ, ‖ν x‖ ≤ 1) := by
    have hcoord :
        ∀ i : Fin n, (∀ᵐ x ∂μ, |ν x i| ≤ (1 : ℝ)) := by
      intro i
      -- Show `posPart.rnDeriv μ ≤ 1` and `negPart.rnDeriv μ ≤ 1` μ-a.e using `≤ μ`.
      set s : MeasureTheory.SignedMeasure α := coordSignedMeasure (n := n) v i
      have htv_le : s.totalVariation ≤ μ := by
        simpa [μ, s] using coordSignedMeasure_totalVariation_le_totalVariation (n := n) (v := v) i
      have hpos_le : s.toJordanDecomposition.posPart ≤ μ := by
        intro t
        have : s.toJordanDecomposition.posPart t ≤ s.totalVariation t := by
          simp only [MeasureTheory.SignedMeasure.totalVariation, MeasureTheory.Measure.coe_add, Pi.add_apply,
            self_le_add_right]
        exact this.trans (htv_le t)
      have hneg_le : s.toJordanDecomposition.negPart ≤ μ := by
        intro t
        have : s.toJordanDecomposition.negPart t ≤ s.totalVariation t := by
          simp only [MeasureTheory.SignedMeasure.totalVariation, MeasureTheory.Measure.coe_add, Pi.add_apply, self_le_add_left]
        exact this.trans (htv_le t)
      have hpos_rn :
          (s.toJordanDecomposition.posPart.rnDeriv μ) ≤ᵐ[μ] 1 := by
        exact MeasureTheory.Measure.rnDeriv_le_one_of_le (μ := s.toJordanDecomposition.posPart) (ν := μ) hpos_le
      have hneg_rn :
          (s.toJordanDecomposition.negPart.rnDeriv μ) ≤ᵐ[μ] 1 := by
        exact MeasureTheory.Measure.rnDeriv_le_one_of_le (μ := s.toJordanDecomposition.negPart) (ν := μ) hneg_le
      have hdef :
          s.rnDeriv μ = fun x =>
            (s.toJordanDecomposition.posPart.rnDeriv μ x).toReal -
              (s.toJordanDecomposition.negPart.rnDeriv μ x).toReal := by
        simp only [MeasureTheory.SignedMeasure.rnDeriv_def]
      have hpos0 : (∀ᵐ x ∂μ, 0 ≤ (s.toJordanDecomposition.posPart.rnDeriv μ x).toReal) := by
        filter_upwards with x
        exact ENNReal.toReal_nonneg
      have hneg0 : (∀ᵐ x ∂μ, 0 ≤ (s.toJordanDecomposition.negPart.rnDeriv μ x).toReal) := by
        filter_upwards with x
        exact ENNReal.toReal_nonneg
      filter_upwards [hpos_rn, hneg_rn, hpos0, hneg0] with x hxpos hxneg hxpos0 hxneg0
      have hxpos1 : (s.toJordanDecomposition.posPart.rnDeriv μ x).toReal ≤ 1 := by
        have hxpos' : s.toJordanDecomposition.posPart.rnDeriv μ x ≤ ENNReal.ofReal (1 : ℝ) := by
          simpa [ENNReal.ofReal_one] using hxpos
        simpa using (ENNReal.toReal_le_of_le_ofReal zero_le_one hxpos')
      have hxneg1 : (s.toJordanDecomposition.negPart.rnDeriv μ x).toReal ≤ 1 := by
        have hxneg' : s.toJordanDecomposition.negPart.rnDeriv μ x ≤ ENNReal.ofReal (1 : ℝ) := by
          simpa [ENNReal.ofReal_one] using hxneg
        simpa using (ENNReal.toReal_le_of_le_ofReal zero_le_one hxneg')
      have hbounds :
          -1 ≤
              (s.toJordanDecomposition.posPart.rnDeriv μ x).toReal -
                (s.toJordanDecomposition.negPart.rnDeriv μ x).toReal ∧
            (s.toJordanDecomposition.posPart.rnDeriv μ x).toReal -
                (s.toJordanDecomposition.negPart.rnDeriv μ x).toReal ≤ 1 := by
        constructor
        · have : (s.toJordanDecomposition.posPart.rnDeriv μ x).toReal -
              (s.toJordanDecomposition.negPart.rnDeriv μ x).toReal ≥ 0 - 1 := by
            nlinarith [hxpos0, hxneg1]
          simpa using this
        · have : (s.toJordanDecomposition.posPart.rnDeriv μ x).toReal -
              (s.toJordanDecomposition.negPart.rnDeriv μ x).toReal ≤ 1 - 0 := by
            nlinarith [hxpos1, hxneg0]
          simpa using this
      have : |(s.toJordanDecomposition.posPart.rnDeriv μ x).toReal -
            (s.toJordanDecomposition.negPart.rnDeriv μ x).toReal| ≤ (1 : ℝ) := by
        exact abs_le.2 hbounds
      simpa [ν, s, hdef] using this
    have hcoord_all : ∀ᵐ x ∂μ, ∀ i : Fin n, |ν x i| ≤ (1 : ℝ) :=
      (MeasureTheory.ae_all_iff.2 hcoord)
    filter_upwards [hcoord_all] with x hx
    refine (pi_norm_le_iff_of_nonneg (r := (1 : ℝ)) (by positivity)).2 ?_
    intro i
    simpa [Real.norm_eq_abs] using (hx i)
  have hv : μ.withDensityᵥ ν = v := by
    have hν_int : MeasureTheory.Integrable ν μ := by
      -- Integrability holds coordinatewise by boundedness, then use `integrable_pi_iff`.
      have hcoord_int : ∀ i : Fin n, MeasureTheory.Integrable (fun x => ν x i) μ := by
        intro i
        have hcoord : (∀ᵐ x ∂μ, |ν x i| ≤ (1 : ℝ)) := by
          have hall : (∀ᵐ x ∂μ, ∀ j : Fin n, ‖ν x j‖ ≤ (1 : ℝ)) := by
            filter_upwards [hν_norm] with x hx
            have hx' := (pi_norm_le_iff_of_nonneg (r := (1 : ℝ)) (by positivity)).1 hx
            exact hx'
          filter_upwards [hall] with x hx
          simpa [Real.norm_eq_abs] using hx i
        exact MeasureTheory.integrable_of_ae_abs_le_const (μ := μ) (g := fun x => ν x i) (C := (1 : ℝ))
          (hg_meas := (MeasureTheory.SignedMeasure.measurable_rnDeriv
            (coordSignedMeasure (n := n) v i) μ).aestronglyMeasurable)
          (hg_bound := (by simpa using hcoord))
      exact (MeasureTheory.integrable_pi_iff (μ := μ) (f := ν)).2 hcoord_int
    ext s hs i
    set sSM : MeasureTheory.SignedMeasure α := coordSignedMeasure (n := n) v i
    have htv_le : sSM.totalVariation ≤ μ := by
      simpa [μ, sSM] using coordSignedMeasure_totalVariation_le_totalVariation (n := n) (v := v) i
    have habs :
        MeasureTheory.VectorMeasure.AbsolutelyContinuous sSM μ.toENNRealVectorMeasure := by
      have htv_ac :
          MeasureTheory.Measure.AbsolutelyContinuous sSM.totalVariation μ :=
        MeasureTheory.Measure.absolutelyContinuous_of_le htv_le
      exact
        (MeasureTheory.SignedMeasure.absolutelyContinuous_ennreal_iff sSM μ.toENNRealVectorMeasure).2
          (by simpa using htv_ac)
    have hwd : μ.withDensityᵥ (sSM.rnDeriv μ) = sSM := by
      simpa [sSM] using
        (MeasureTheory.SignedMeasure.withDensityᵥ_rnDeriv_eq (s := sSM) (μ := μ) habs)
    have hset := congrArg (fun t : MeasureTheory.SignedMeasure α => t s) hwd
    have hleft :
        (μ.withDensityᵥ ν) s i = ∫ x in s, sSM.rnDeriv μ x ∂μ := by
      -- Expand `withDensityᵥ` for the vector measure and take the `i`-th coordinate.
      have hwdv : μ.withDensityᵥ ν s = ∫ x in s, ν x ∂μ := by
        simpa using
          (MeasureTheory.withDensityᵥ_apply (μ := μ) (f := ν) (E := (Fin n → ℝ)) hν_int hs)
      have hproj :
          (∫ x in s, ν x ∂μ) i = ∫ x in s, ν x i ∂μ := by
        have hcoord_int' : ∀ j : Fin n, MeasureTheory.Integrable (fun x => ν x j) (μ.restrict s) := by
          intro j
          exact (hν_int.eval j).restrict
        simpa using
          (MeasureTheory.eval_integral (X := α) (μ := μ.restrict s) (f := ν) (hf := hcoord_int') i)
      simp only [ν, sSM, hwdv, hproj]
    have hright :
        sSM s = ∫ x in s, sSM.rnDeriv μ x ∂μ := by
      have hwdsm :
          μ.withDensityᵥ (sSM.rnDeriv μ) s = ∫ x in s, sSM.rnDeriv μ x ∂μ := by
        simpa using (MeasureTheory.withDensityᵥ_apply (μ := μ) (f := sSM.rnDeriv μ) (E := ℝ)
          (MeasureTheory.SignedMeasure.integrable_rnDeriv sSM μ) hs)
      simpa [hwdsm] using hset.symm
    have : ∫ (x : α) in s, sSM.rnDeriv μ x ∂μ = (v s i) := by
      simpa [sSM, coordSignedMeasure_apply] using hright.symm
    simpa [this] using hleft
  refine ⟨ν, ?_, ?_, ?_⟩
  · simpa [μ] using hν_meas
  · simpa [μ] using hν_norm
  · simpa [μ] using hv

/-- Polar decomposition with the ℓ2 bound: if `v` has finite total variation `μ`, there is an a.e.
strongly measurable `ν` with `l2Norm (ν x) ≤ 1` `μ`-a.e. and `v = μ.withDensityᵥ ν`. This is
the form that avoids a dimension factor when the boundary measure is compared with the perimeter.

The density is built from the coordinate RN derivatives. For each direction `w` in the ℓ2 unit
ball, `|⟪ν, w⟫| ≤ 1` a.e.; taking a countable dense set of directions gives the bound on
`l2Norm ν`. -/
theorem exists_withDensityᵥ_eq_totalVariation_l2Norm_le_one
    (v : MeasureTheory.VectorMeasure α (Fin n → ℝ))
    [MeasureTheory.IsFiniteMeasure (totalVariation (n := n) v)] :
    ∃ ν : α → (Fin n → ℝ),
      MeasureTheory.AEStronglyMeasurable ν (totalVariation (n := n) v) ∧
        (∀ᵐ x ∂(totalVariation (n := n) v), l2Norm (n := n) (ν x) ≤ 1) ∧
        (totalVariation (n := n) v).withDensityᵥ ν = v := by
  classical
  let μ : MeasureTheory.Measure α := totalVariation (n := n) v
  have : MeasureTheory.IsFiniteMeasure μ := by
    simpa [μ] using (inferInstance : MeasureTheory.IsFiniteMeasure (totalVariation (n := n) v))
  have : MeasureTheory.SigmaFinite μ := by infer_instance
  let ν : α → (Fin n → ℝ) := fun x i => (coordSignedMeasure (n := n) v i).rnDeriv μ x
  have hν_meas : MeasureTheory.AEStronglyMeasurable ν μ := by
    have hmeas : Measurable ν := by
      refine measurable_pi_iff.2 ?_
      intro i
      exact MeasureTheory.SignedMeasure.measurable_rnDeriv (coordSignedMeasure (n := n) v i) μ
    exact hmeas.aestronglyMeasurable
  have hv : μ.withDensityᵥ ν = v := by
    -- Coordinatewise integrability from the domination `coord.totalVariation ≤ μ` and the RN bound.
    have hcoord_int : ∀ i : Fin n, MeasureTheory.Integrable (fun x => ν x i) μ := by
      intro i
      set sSM : MeasureTheory.SignedMeasure α := coordSignedMeasure (n := n) v i
      have htv_le : sSM.totalVariation ≤ μ := by
        simpa [μ, sSM] using coordSignedMeasure_totalVariation_le_totalVariation (n := n) (v := v) i
      have habs : ∀ᵐ x ∂μ, |sSM.rnDeriv μ x| ≤ (1 : ℝ) := by
        simpa [μ, sSM] using
          (ForMathlib.SignedMeasure.ae_abs_rnDeriv_le_one_of_totalVariation_le (s := sSM) (μ := μ) htv_le)
      have hmeas_i :
          MeasureTheory.AEStronglyMeasurable (fun x => sSM.rnDeriv μ x) μ :=
        (MeasureTheory.SignedMeasure.measurable_rnDeriv sSM μ).aestronglyMeasurable
      have hint : MeasureTheory.Integrable (fun x => sSM.rnDeriv μ x) μ :=
        MeasureTheory.integrable_of_ae_abs_le_const (μ := μ) (g := fun x => sSM.rnDeriv μ x) (C := (1 : ℝ))
          (hg_meas := hmeas_i) (hg_bound := habs)
      simpa [ν, sSM] using hint
    have hν_int : MeasureTheory.Integrable ν μ := by
      exact (MeasureTheory.integrable_pi_iff (μ := μ) (f := ν)).2 hcoord_int
    ext s hs i
    set sSM : MeasureTheory.SignedMeasure α := coordSignedMeasure (n := n) v i
    have htv_le : sSM.totalVariation ≤ μ := by
      simpa [μ, sSM] using coordSignedMeasure_totalVariation_le_totalVariation (n := n) (v := v) i
    have habs :
        MeasureTheory.VectorMeasure.AbsolutelyContinuous sSM μ.toENNRealVectorMeasure := by
      have htv_ac :
          MeasureTheory.Measure.AbsolutelyContinuous sSM.totalVariation μ :=
        MeasureTheory.Measure.absolutelyContinuous_of_le htv_le
      exact
        (MeasureTheory.SignedMeasure.absolutelyContinuous_ennreal_iff sSM μ.toENNRealVectorMeasure).2
          (by simpa using htv_ac)
    have hwd : μ.withDensityᵥ (sSM.rnDeriv μ) = sSM := by
      simpa [sSM] using
        (MeasureTheory.SignedMeasure.withDensityᵥ_rnDeriv_eq (s := sSM) (μ := μ) habs)
    have hset := congrArg (fun t : MeasureTheory.SignedMeasure α => t s) hwd
    have hleft :
        (μ.withDensityᵥ ν) s i = ∫ x in s, sSM.rnDeriv μ x ∂μ := by
      have hwdv : μ.withDensityᵥ ν s = ∫ x in s, ν x ∂μ := by
        simpa using
          (MeasureTheory.withDensityᵥ_apply (μ := μ) (f := ν) (E := (Fin n → ℝ)) hν_int hs)
      have hproj :
          (∫ x in s, ν x ∂μ) i = ∫ x in s, ν x i ∂μ := by
        have hcoord_int' : ∀ j : Fin n, MeasureTheory.Integrable (fun x => ν x j) (μ.restrict s) := by
          intro j
          exact (hcoord_int j).restrict
        simpa using
          (MeasureTheory.eval_integral (X := α) (μ := μ.restrict s) (f := ν) (hf := hcoord_int') i)
      simp only [hwdv, hproj, ν, sSM]
    have hright :
        sSM s = ∫ x in s, sSM.rnDeriv μ x ∂μ := by
      have hwdsm :
          μ.withDensityᵥ (sSM.rnDeriv μ) s = ∫ x in s, sSM.rnDeriv μ x ∂μ := by
        simpa using (MeasureTheory.withDensityᵥ_apply (μ := μ) (f := sSM.rnDeriv μ) (E := ℝ)
          (MeasureTheory.SignedMeasure.integrable_rnDeriv sSM μ) hs)
      simpa [hwdsm] using hset.symm
    have : (μ.withDensityᵥ ν) s i = sSM s := by
      simpa using hleft.trans hright.symm
    simpa [μ, sSM, coordSignedMeasure_apply] using this

  -- For each direction `w` with `‖w‖₂ ≤ 1`, the directional signed measure has RN derivative
  -- bounded by `1` μ-a.e.
  have hdir :
      ∀ w : Fin n → ℝ, l2Norm (n := n) w ≤ 1 →
        (∀ᵐ x ∂μ, |(directionSignedMeasure (n := n) v w).rnDeriv μ x| ≤ (1 : ℝ)) := by
    intro w hw
    have htv_le : (directionSignedMeasure (n := n) v w).totalVariation ≤ μ := by
      have := directionSignedMeasure_totalVariation_le_totalVariation (n := n) (v := v) (w := w) hw
      simpa [μ] using this
    -- Convert setwise domination into a pointwise RN derivative bound.
    simpa [μ] using
      (ForMathlib.SignedMeasure.ae_abs_rnDeriv_le_one_of_totalVariation_le
        (s := directionSignedMeasure (n := n) v w) (μ := μ) htv_le)

  -- Using linearity of RN derivatives, this yields the bound `|∑ i, w i * rnDeriv_i| ≤ 1` μ-a.e.
  have hdot :
      ∀ w : Fin n → ℝ, l2Norm (n := n) w ≤ 1 →
        (∀ᵐ x ∂μ, |∑ i : Fin n, (w i) * (coordSignedMeasure (n := n) v i).rnDeriv μ x| ≤ (1 : ℝ)) := by
    intro w hw
    have hlin :
        (directionSignedMeasure (n := n) v w).rnDeriv μ =ᵐ[μ]
          fun x => ∑ i : Fin n, (w i) * (coordSignedMeasure (n := n) v i).rnDeriv μ x := by
      simpa [μ] using
        (directionSignedMeasure_rnDeriv_eq_sum_mul_rnDeriv_coordSignedMeasure (n := n) (v := v) (w := w))
    filter_upwards [hdir w hw, hlin] with x hx hxeq
    simpa [hxeq] using hx

  refine ⟨ν, ?_, ?_, ?_⟩
  · simpa [μ] using hν_meas
  · -- Upgrade the “for each fixed direction `w`” bound to a simultaneous `μ`-a.e. bound by
    -- restricting to a countable dense family of directions.
    -- Dense family of directions in the ℓ2 unit ball (in the subtype topology).
    let unitBall : Set (Fin n → ℝ) := {w | l2Norm (n := n) w ≤ 1}
    have hunit_nonempty : (Nonempty {w : Fin n → ℝ // l2Norm (n := n) w ≤ 1}) := by
      refine ⟨⟨0, by simp [l2Norm]⟩⟩
    let seq : ℕ → {w : Fin n → ℝ // l2Norm (n := n) w ≤ 1} :=
      TopologicalSpace.denseSeq {w : Fin n → ℝ // l2Norm (n := n) w ≤ 1}
    have hseq_dense : DenseRange seq := by
      simp only [TopologicalSpace.denseRange_denseSeq, seq]
    have hseq_dense_set : Dense (Set.range seq) := by
      have : closure (Set.range seq) = Set.univ := hseq_dense.closure_range
      exact (dense_iff_closure_eq.2 this)
    let t : Set (Fin n → ℝ) := Subtype.val '' (Set.range seq)
    have ht_unit : t ⊆ unitBall := by
      intro w hw
      rcases hw with ⟨w', ⟨k, rfl⟩, rfl⟩
      exact (seq k).2
    have h_dense : unitBall ⊆ closure t := by
      have :=
        (Continuous.range_subset_closure_image_dense
          (f := (fun w : {w : Fin n → ℝ // l2Norm (n := n) w ≤ 1} => (w : Fin n → ℝ)))
          (hf := continuous_subtype_val) hseq_dense_set)
      simpa [unitBall, t, Set.image_image] using this

    -- Get a single `μ`-a.e. event on which the inequality holds for all `k : ℕ`.
    have hcount : (Countable (Set.range seq)) := Set.countable_range seq
    have hall :
        (∀ᵐ x ∂μ, ∀ k : ℕ,
          |∑ i : Fin n, ((seq k).1 i) *
              (coordSignedMeasure (n := n) v i).rnDeriv μ x| ≤ (1 : ℝ)) := by
      have h_each :
          ∀ k : ℕ,
            (∀ᵐ x ∂μ,
              |∑ i : Fin n, ((seq k).1 i) *
                  (coordSignedMeasure (n := n) v i).rnDeriv μ x| ≤ (1 : ℝ)) := by
        intro k
        have hk : l2Norm (n := n) (seq k).1 ≤ 1 := by
          exact (seq k).2
        simpa using (hdot (w := (seq k).1) hk)
      simpa using (MeasureTheory.ae_all_iff.2 h_each)

    -- Conclude `‖ν x‖₂ ≤ 1` on that a.e. set, using the dense upgrade lemma.
    filter_upwards [hall] with x hx
    have hu : ∀ w : Fin n → ℝ, w ∈ t → |∑ i : Fin n, (ν x i) * w i| ≤ (1 : ℝ) := by
      intro w hw
      rcases hw with ⟨w', ⟨k, rfl⟩, rfl⟩
      simpa [ν, mul_comm, mul_left_comm, mul_assoc] using (hx k)
    have : l2Norm (n := n) (ν x) ≤ 1 := by
      exact Gaussian.BV.l2Norm_le_one_of_forall_abs_sum_mul_le_one_of_dense (n := n)
        (u := ν x) (t := t) h_dense hu
    simpa using this
  · simpa [μ] using hv

/--
For the polar density `ν` chosen in `exists_withDensityᵥ_eq_totalVariation_l2Norm_le_one`,
`l2Norm (ν x) = 1` almost everywhere with respect to the total variation measure.

This is the standard unit-normal fact for polar decomposition; it identifies
`∫_s ⟪ν, ν⟫ d|D|` with `|D| s` when the boundary measure is compared with the perimeter.
-/
theorem ae_l2Norm_eq_one_of_exists_withDensityᵥ_eq_totalVariation_l2Norm_le_one
    (v : MeasureTheory.VectorMeasure α (Fin n → ℝ))
    [MeasureTheory.IsFiniteMeasure (totalVariation (n := n) v)] :
    let μ : MeasureTheory.Measure α := totalVariation (n := n) v
    let ν : α → (Fin n → ℝ) :=
      Classical.choose (exists_withDensityᵥ_eq_totalVariation_l2Norm_le_one (n := n) (v := v))
    ∀ᵐ x ∂μ, l2Norm (n := n) (ν x) = 1 := by
  classical
  simp (config := { zeta := true }) only
  set μ : MeasureTheory.Measure α := totalVariation (n := n) v
  have : MeasureTheory.IsFiniteMeasure μ := by
    simpa [μ] using (inferInstance : MeasureTheory.IsFiniteMeasure (totalVariation (n := n) v))
  set ν : α → (Fin n → ℝ) :=
    Classical.choose (exists_withDensityᵥ_eq_totalVariation_l2Norm_le_one (n := n) (v := v))
  have hν_spec :
      MeasureTheory.AEStronglyMeasurable ν μ ∧
        (∀ᵐ x ∂μ, l2Norm (n := n) (ν x) ≤ 1) ∧
        μ.withDensityᵥ ν = v := by
    simpa [μ, ν] using
      (Classical.choose_spec (exists_withDensityᵥ_eq_totalVariation_l2Norm_le_one (n := n) (v := v)))
  have hν_meas : MeasureTheory.AEStronglyMeasurable ν μ := hν_spec.1
  have hν_le : ∀ᵐ x ∂μ, l2Norm (n := n) (ν x) ≤ 1 := hν_spec.2.1
  have hwd : μ.withDensityᵥ ν = v := hν_spec.2.2

  let g : α → ℝ := fun x => l2Norm (n := n) (ν x)
  have hg_meas : MeasureTheory.AEStronglyMeasurable g μ := by
    simpa [g] using (continuous_l2Norm (n := n)).comp_aestronglyMeasurable hν_meas
  have hg_nonneg : ∀ x, 0 ≤ g x := by
    intro x
    simp [g, l2Norm]
  have hg_le_one : ∀ᵐ x ∂μ, g x ≤ 1 := by
    simpa [g] using hν_le
  have hg_int : MeasureTheory.Integrable g μ :=
    MeasureTheory.integrable_of_ae_norm_le_const (μ := μ) (g := g) (C := (1 : ℝ))
      (hg_meas := hg_meas) (hg_bound := by
        filter_upwards [hg_le_one] with x hx
        have hx0 : 0 ≤ g x := hg_nonneg x
        simpa [Real.norm_eq_abs, abs_of_nonneg hx0] using hx)

  -- Show that `∫_s g = μ(s).toReal` for all measurable `s`.
  have hsetIntegral_eq (s : Set α) (hs : MeasurableSet s) :
      (∫ x in s, g x ∂μ) = (μ s).toReal := by
    -- Upper bound: `g ≤ 1` gives `∫_s g ≤ μ(s).toReal`.
    have hle : (∫ x in s, g x ∂μ) ≤ (μ s).toReal := by
      have hle_ae : g ≤ᵐ[μ.restrict s] fun _ => (1 : ℝ) := by
        refine (MeasureTheory.ae_restrict_iff' hs).2 ?_
        filter_upwards [hg_le_one] with x hx
        intro _hxmem
        exact hx
      have hg_int_s : MeasureTheory.Integrable g (μ.restrict s) := hg_int.restrict
      have h1_int_s : MeasureTheory.Integrable (fun _ : α => (1 : ℝ)) (μ.restrict s) :=
        (MeasureTheory.integrable_const (1 : ℝ))
      have hbound := MeasureTheory.integral_mono_ae hg_int_s h1_int_s hle_ae
      have hone : (∫ _ : α, (1 : ℝ) ∂(μ.restrict s)) = (μ s).toReal := by
        simp [MeasureTheory.integral_const, MeasureTheory.Measure.real,
          MeasureTheory.Measure.restrict_apply_univ]
      rw [hone] at hbound
      exact hbound

    -- Lower bound: `μ s = |μ.withDensityᵥ ν| s ≤ ∫_s ‖ν‖₂`.
    have hμs_ne : μ s ≠ ⊤ := by
      have huniv : μ Set.univ < ⊤ := by
        simp only [MeasureTheory.measure_lt_top]
      have : μ s < ⊤ := (μ.mono (Set.subset_univ s)) |>.trans_lt huniv
      exact ne_of_lt this
    have hbot :
        μ s ≤ ENNReal.ofReal (∫ x in s, g x ∂μ) := by
      -- Use `variationPre_withDensityᵥ_le_ofReal_integral_l2Norm` on `μ.withDensityᵥ ν`.
      have hν_meas_coord :
          ∀ i : Fin n, MeasureTheory.AEStronglyMeasurable (fun x => (ν x) i) μ := by
        intro i
        simpa using (continuous_apply i).comp_aestronglyMeasurable hν_meas
      have hcoord_int : ∀ i : Fin n, MeasureTheory.Integrable (fun x => (ν x) i) μ := by
        intro i
        have hmeas_i : MeasureTheory.AEStronglyMeasurable (fun x => (ν x) i) μ :=
          hν_meas_coord i
        have hbd_i : ∀ᵐ x ∂μ, |(ν x) i| ≤ (1 : ℝ) := by
          filter_upwards [hν_le] with x hx
          have : |(ν x) i| ≤ l2Norm (n := n) (ν x) := abs_coord_le_l2Norm (n := n) (v := ν x) i
          exact this.trans hx
        exact MeasureTheory.integrable_of_ae_abs_le_const (μ := μ) (g := fun x => (ν x) i) (C := (1 : ℝ))
          (hg_meas := hmeas_i) (hg_bound := hbd_i)
      have hνVec_int : MeasureTheory.Integrable ν μ :=
        (MeasureTheory.integrable_pi_iff (μ := μ) (f := ν)).2 hcoord_int
      have hν_int : MeasureTheory.Integrable (fun x => l2Norm (n := n) (ν x)) μ := by
        simpa [g] using hg_int
      have htv_pre :
          VectorVariation.variationPre (α := α) (n := n) (μ.withDensityᵥ ν) s ≤
            ENNReal.ofReal (∫ x in s, l2Norm (n := n) (ν x) ∂μ) :=
        VectorVariation.variationPre_withDensityᵥ_le_ofReal_integral_l2Norm (α := α) (n := n)
          (μ := μ) (ν := ν) hν_meas_coord hνVec_int hν_int s
      have htv :
          VectorVariation.totalVariation (α := α) (n := n) (μ.withDensityᵥ ν) s ≤
            ENNReal.ofReal (∫ x in s, l2Norm (n := n) (ν x) ∂μ) := by
        simpa [VectorVariation.totalVariation_apply (α := α) (n := n) (v := μ.withDensityᵥ ν) s hs] using htv_pre
      -- `μ = |v|` and `v = μ.withDensityᵥ ν`, so `μ s = |μ.withDensityᵥ ν| s`.
      have hμs :
          μ s = VectorVariation.totalVariation (α := α) (n := n) (μ.withDensityᵥ ν) s := by
        simp only [μ, hwd]
      simpa [hμs] using htv

    have hge : (μ s).toReal ≤ ∫ x in s, g x ∂μ := by
      have htop : ENNReal.ofReal (∫ x in s, g x ∂μ) ≠ ⊤ := by simp
      have := (ENNReal.toReal_le_toReal hμs_ne htop).2 hbot
      have hnonneg : 0 ≤ ∫ x in s, g x ∂μ :=
        MeasureTheory.integral_nonneg (fun x => hg_nonneg x)
      simpa [ENNReal.toReal_ofReal hnonneg] using this

    exact le_antisymm (by
      exact hle) (by
      exact hge)

  -- Apply `Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero` to `1 - g`.
  have h_one_sub_int : MeasureTheory.Integrable (fun x => (1 : ℝ) - g x) μ :=
    (MeasureTheory.integrable_const (1 : ℝ)).sub hg_int
  have h_one_sub_zero :
      ∀ s : Set α, MeasurableSet s → μ s < ⊤ → ∫ x in s, ((1 : ℝ) - g x) ∂μ = 0 := by
    intro s hs hμs
    have hEq : (∫ x in s, g x ∂μ) = (μ s).toReal := hsetIntegral_eq s hs
    calc
      ∫ x in s, ((1 : ℝ) - g x) ∂μ
          = (∫ x in s, (1 : ℝ) ∂μ) - (∫ x in s, g x ∂μ) := by
              have h1 : MeasureTheory.Integrable (fun _ : α => (1 : ℝ)) (μ.restrict s) :=
                MeasureTheory.integrable_const (1 : ℝ)
              have hg : MeasureTheory.Integrable g (μ.restrict s) := hg_int.restrict
              have := MeasureTheory.integral_sub h1 hg
              simpa [MeasureTheory.integral, hs, sub_eq_add_neg, add_assoc] using this
      _ = (μ s).toReal - (∫ x in s, g x ∂μ) := by
              simp only [MeasureTheory.integral_const, MeasureTheory.Measure.real, MeasurableSet.univ,
                MeasureTheory.Measure.restrict_apply, Set.univ_inter, smul_eq_mul, mul_one]
      _ = 0 := by simp [hEq]

  have hone_sub_ae :
      (fun x => (1 : ℝ) - g x) =ᵐ[μ] 0 :=
    MeasureTheory.Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero h_one_sub_int h_one_sub_zero
  have hg_one : g =ᵐ[μ] fun _ => (1 : ℝ) := by
    filter_upwards [hone_sub_ae] with x hx
    have : (1 : ℝ) - g x = 0 := by simpa using hx
    linarith
  filter_upwards [hg_one] with x hx
  simpa [g] using hx

/-- Polar decomposition with the dimension-dependent bound `l2Norm (ν x) ≤ √n` a.e., deduced from
the sup-norm bound of `exists_withDensityᵥ_eq_totalVariation`. The sharp bound is
`exists_withDensityᵥ_eq_totalVariation_l2Norm_le_one`. -/
theorem exists_withDensityᵥ_eq_totalVariation_l2Norm_le_sqrt_card
    (v : MeasureTheory.VectorMeasure α (Fin n → ℝ))
    [MeasureTheory.IsFiniteMeasure (totalVariation (n := n) v)] :
    ∃ ν : α → (Fin n → ℝ),
      MeasureTheory.AEStronglyMeasurable ν (totalVariation (n := n) v) ∧
        (∀ᵐ x ∂(totalVariation (n := n) v), l2Norm (n := n) (ν x) ≤ Real.sqrt n) ∧
        (totalVariation (n := n) v).withDensityᵥ ν = v := by
  classical
  rcases exists_withDensityᵥ_eq_totalVariation (n := n) (v := v) with ⟨ν, hν_meas, hν_norm, hv⟩
  refine ⟨ν, hν_meas, ?_, hv⟩
  filter_upwards [hν_norm] with x hx
  have hxcoord : ∀ i : Fin n, |ν x i| ≤ (1 : ℝ) := by
    have hx' := (pi_norm_le_iff_of_nonneg (r := (1 : ℝ)) (by positivity)).1 hx
    intro i
    simpa [Real.norm_eq_abs] using hx' i
  exact l2Norm_le_sqrt_card_of_abs_le_one (n := n) (v := ν x) hxcoord

end VectorVariation

end

end Gaussian
