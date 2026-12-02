import Gaussian.Linear.Moment
import Gaussian.Measure.MeanComplex
import UniqueGames.ConstantRegime.Coordinates.GaussianTailReduction
import UniqueGames.ConstantRegime.Coordinates.TailBasis.GroupedComparison
import Gaussian.Isoperimetry.PathB
import Gaussian.CDF.Monotone
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# UniqueGames.ConstantRegime.Coordinates.TailBasis.GroupedComparisonCounterexample

Counterexample route for the grouped head-support comparison theorem at `q = 2`.

The idea is the same as in the earlier obstruction attempt, but we avoid the broken
`ForMathlib.Probability.GaussianAbsThirdMoment` dependency. Instead we use:

* a qualitative lower bound `1 < E[|Z|^3]` for a one-dimensional standard Gaussian;
* unbounded growth of powers of a real number greater than `1`.

This lets us choose a sufficiently large pure-Gaussian support size and refute the grouped
comparison theorem at the Wolff parameter.
-/

namespace UniqueGames.ConstantRegime

open Gaussian
open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators

noncomputable section

private def fullOnePoint (R : ℕ) : LongCodePoint 2 R := fun _ => (1 : LongCodeValue 2)

private def deltaFullOneCoeff (R : ℕ) (β : LongCodePoint 2 R) : ℂ :=
  if β = fullOnePoint R then 1 else 0

private def gaussianDimTwoEquiv (R : ℕ) : Fin (longCodePaperGaussianDim 2 R) ≃ Fin R :=
  Equiv.cast (by
    simp [longCodePaperGaussianDim, longCodePaperGaussianIndex,
      LongCodePaperGaussianLabel, LongCodeValue])

private def gaussianInputOfFinTwo (R : ℕ) (y : Fin R → ℝ) :
    Fin (longCodePaperGaussianDim 2 R) → ℝ :=
  fun x => y ((gaussianDimTwoEquiv R) x)

private lemma longCodeDegree_fullOnePoint (R : ℕ) :
    longCodeDegree (q := 2) (fullOnePoint R) = R := by
  simp [fullOnePoint, longCodeDegree, longCodeSupport]

private lemma fullOnePoint_mem_degreeSupport (R : ℕ) :
    fullOnePoint R ∈ longCodePaperCoordinateTailDegreeSupport (q := 2) (R := R) (R + 1) := by
  simp [longCodePaperCoordinateTailDegreeSupport, longCodeDegree_fullOnePoint]

private lemma headSupport_card_fullOnePoint_last (R : ℕ) :
    (longCodePaperCoordinateHeadGaussianSupport
      (q := 2) (R := R) (Fin.last R).1 (fullOnePoint R)).card = R := by
  simpa [fullOnePoint] using
    card_longCodePaperCoordinateHeadGaussianSupport
      (q := 2) (R := R) (Fin.last R).1 (fullOnePoint R)

private lemma tailBasisDiscreteProd_last_fullOnePoint
    (R : ℕ)
    (x : LongCodePoint 2 (R + 1)) :
    longCodePaperCoordinateTailBasisDiscreteProd
        (q := 2) (R := R) (Fin.last R).1 (fullOnePoint R) (longCodePointTail (q := 2) (Fin.last R) x)
      = 1 := by
  unfold longCodePaperCoordinateTailBasisDiscreteProd
  refine Finset.prod_eq_one ?_
  intro j hj
  exfalso
  exact Nat.not_le_of_lt j.2 (Finset.mem_filter.mp hj).2

private lemma tailBasisSum_fullOnePoint
    (R : ℕ)
    (η : ℝ)
    (x : LongCodePoint 2 (R + 1))
    (z : Fin (longCodePaperGaussianDim 2 (R + 1)) → ℝ) :
    longCodePaperCoordinateTailBasisSumC (q := 2) (R := R) (R + 1) (Fin.last R)
        (fun β => (((η ^ longCodeDegree (q := 2) β : ℝ) : ℂ) * deltaFullOneCoeff R β))
        x z
      =
    (((η ^ R : ℝ) : ℂ)) *
      longCodePaperCoordinateHeadGaussianMonomial (q := 2) (R := R) R (fullOnePoint R)
        (longCodePaperGaussianTail (q := 2) (R := R) (Fin.last R) z) := by
  classical
  unfold longCodePaperCoordinateTailBasisSumC
  rw [Finset.sum_eq_single (fullOnePoint R)]
  · have hdiscrete :
        longCodePaperCoordinateTailBasisDiscreteProd
            (q := 2) (R := R) R (fullOnePoint R)
            (longCodePointTail (q := 2) (Fin.last R) x)
          = 1 := by
      simpa using tailBasisDiscreteProd_last_fullOnePoint R x
    rw [ite_eq_left (by simp [longCodeDegree_fullOnePoint])]
    simp [deltaFullOneCoeff, longCodeDegree_fullOnePoint]
    rw [longCodePaperCoordinateTailBasisC_eq_headGaussianProd_mul_discreteProd]
    rw [longCodePaperCoordinateTailBasisHeadGaussianProd_eq_headGaussianMonomial]
    rw [hdiscrete, mul_one]
    exact Or.inl rfl
  · intro β hβ hne
    by_cases hdeg : longCodeDegree (q := 2) β < R + 1
    · simp [deltaFullOneCoeff, hdeg, hne]
    · simp [hdeg]
  · intro hmem
    simp at hmem

private lemma tailNoisyBlockSum_fullOnePoint_hit
    (R : ℕ)
    (η : ℝ)
    (x : LongCodePoint 2 (R + 1)) :
    longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
        (q := 2) (R := R) η (R + 1) (Fin.last R) (deltaFullOneCoeff R)
        (longCodePaperCoordinateHeadGaussianSupport
          (q := 2) (R := R) (Fin.last R).1 (fullOnePoint R))
        x
      = 1 := by
  classical
  unfold longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
    longCodePaperCoordinateTailBasisHeadSupportBlockSumC
  rw [Finset.sum_eq_single (fullOnePoint R)]
  · rw [tailBasisDiscreteProd_last_fullOnePoint]
    simp [deltaFullOneCoeff,
      longCodePaperCoordinateTailBasisDiscretePoint,
      longCodeDegree, longCodeSupport, fullOnePoint]
  · intro β hβ hne
    simp [deltaFullOneCoeff, hne]
  ·
    intro hnotmem
    have hmem :
        fullOnePoint R ∈
          Finset.filter
            (fun β : LongCodePoint 2 R =>
              longCodePaperCoordinateHeadGaussianSupport (q := 2) (R := R) (Fin.last R).1 β =
                longCodePaperCoordinateHeadGaussianSupport (q := 2) (R := R) (Fin.last R).1
                  (fullOnePoint R))
            (longCodePaperCoordinateTailDegreeSupport (q := 2) (R := R) (R + 1)) := by
      simp [fullOnePoint_mem_degreeSupport R]
    exact (hnotmem hmem).elim

private lemma tailNoisyBlockSum_fullOnePoint_miss
    (R : ℕ)
    (η : ℝ)
    (S : Finset (longCodePaperGaussianIndex 2 R))
    (hS :
      S ≠ longCodePaperCoordinateHeadGaussianSupport
        (q := 2) (R := R) (Fin.last R).1 (fullOnePoint R))
    (x : LongCodePoint 2 (R + 1)) :
    longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
        (q := 2) (R := R) η (R + 1) (Fin.last R) (deltaFullOneCoeff R) S x
      = 0 := by
  classical
  unfold longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
    longCodePaperCoordinateTailBasisHeadSupportBlockSumC
  refine Finset.sum_eq_zero ?_
  intro β hβ
  by_cases hEq : β = fullOnePoint R
  · subst hEq
    exfalso
    exact hS ((Finset.mem_filter.mp hβ).2.symm)
  · simp [deltaFullOneCoeff, hEq]

private lemma integral_uniformOfFintype_eq_avg_counterexample
    {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : α → ℝ) :
    ∫ x, f x ∂(Measure.uniformOfFinset (Finset.univ : Finset α)) = Probability.avg f := by
  let μ : Measure α := Measure.uniformOfFinset (Finset.univ : Finset α)
  have : IsFiniteMeasure μ := by infer_instance
  have hf : Integrable f μ := MeasureTheory.Integrable.of_finite (μ := μ) (f := f)
  rw [show Measure.uniformOfFinset (Finset.univ : Finset α) = μ by rfl]
  rw [MeasureTheory.integral_fintype (μ := μ) hf]
  unfold Probability.avg
  rw [Finset.sum_div]
  congr 1
  funext x
  simp only [smul_eq_mul, MeasureTheory.Measure.real]
  simp [μ, div_eq_mul_inv, mul_comm]

private lemma integrable_absCubeProd_gaussianPi
    (R : ℕ) :
    Integrable
      (fun y : Fin R → ℝ => ((∏ i : Fin R, |y i|) ^ (3 : ℕ) : ℝ))
      (Gaussian.gaussianPi R) := by
  have hprod :
      (fun y : Fin R → ℝ => ((∏ i : Fin R, |y i|) ^ (3 : ℕ) : ℝ))
        =
      fun y : Fin R → ℝ => ∏ i : Fin R, |y i| ^ (3 : ℕ) := by
    funext y
    simpa using (Finset.prod_pow Finset.univ (3 : ℕ) (fun i : Fin R => |y i|)).symm
  rw [hprod]
  refine (MeasureTheory.Integrable.fintype_prod
    (ι := Fin R) (E := ℝ) (𝕜 := ℝ)
    (μ := fun _ : Fin R => gaussianReal 0 1)
    (f := fun _ t => |t| ^ (3 : ℕ)) ?_).congr ?_
  · intro i
    simpa using (integrable_abs_rpow_gaussianReal (m := (3 : ℝ)) (by positivity))
  · filter_upwards with y
    simp

private lemma gaussianMean_prod_abs_eq_moment_pow
    (R : ℕ) :
    Gaussian.gaussianMean R (fun y : Fin R → ℝ => ((∏ i : Fin R, |y i|) ^ (3 : ℕ) : ℝ))
      =
    (∫ t : ℝ, |t| ^ (3 : ℕ) ∂(gaussianReal 0 (1 : NNReal))) ^ (R : ℕ) := by
  let X : Fin R → (Fin R → ℝ) → ℝ := fun i y => |y i| ^ (3 : ℕ)
  have hIndCoord :
      ProbabilityTheory.iIndepFun (fun i : Fin R => fun y : Fin R → ℝ => y i) (Gaussian.gaussianPi R) := by
    let μCoord : Fin R → Measure ℝ := fun _ : Fin R => gaussianReal 0 1
    simpa [Gaussian.gaussianPi, μCoord] using
      (ProbabilityTheory.iIndepFun_pi
        (μ := μCoord)
        (X := fun _i : Fin R => (id : ℝ → ℝ))
        (mX := fun _i => (measurable_id : Measurable (id : ℝ → ℝ)).aemeasurable))
  have hIndX : ProbabilityTheory.iIndepFun X (Gaussian.gaussianPi R) := by
    refine (ProbabilityTheory.iIndepFun.comp (μ := Gaussian.gaussianPi R) hIndCoord
      (fun _i : Fin R => fun t : ℝ => |t| ^ (3 : ℕ)) ?_)
    intro i
    fun_prop
  have hMeasX : ∀ i : Fin R, AEStronglyMeasurable (X i) (Gaussian.gaussianPi R) := by
    intro i
    have : Measurable (X i) := by
      simp [X]
      fun_prop
    exact this.aestronglyMeasurable
  have hprod :
      ∫ y : Fin R → ℝ, ∏ i : Fin R, X i y ∂(Gaussian.gaussianPi R)
        =
      ∏ i : Fin R, ∫ y : Fin R → ℝ, X i y ∂(Gaussian.gaussianPi R) := by
    simpa using
      (ProbabilityTheory.iIndepFun.integral_fun_prod_eq_prod_integral
        (μ := Gaussian.gaussianPi R) (X := X) hIndX hMeasX)
  have hcoord :
      ∀ i : Fin R,
        (∫ y : Fin R → ℝ, X i y ∂(Gaussian.gaussianPi R))
          =
        ∫ t : ℝ, |t| ^ (3 : ℕ) ∂(gaussianReal 0 (1 : NNReal)) := by
    intro i
    unfold X
    simpa using
      (MeasureTheory.integral_comp_eval
        (μ := fun _ : Fin R => gaussianReal 0 1)
        (i := i)
        (f := fun t : ℝ => |t| ^ (3 : ℕ))
        ((by fun_prop : AEStronglyMeasurable (fun t : ℝ => |t| ^ (3 : ℕ))
          (gaussianReal 0 1))))
  calc
    Gaussian.gaussianMean R (fun y : Fin R → ℝ => ((∏ i : Fin R, |y i|) ^ (3 : ℕ) : ℝ))
      = ∫ y : Fin R → ℝ, ∏ i : Fin R, X i y ∂(Gaussian.gaussianPi R) := by
          unfold Gaussian.gaussianMean _root_.gaussianMean X
          refine integral_congr_ae ?_
          filter_upwards with y
          simpa [X] using
            (Finset.prod_pow Finset.univ (3 : ℕ) (fun i : Fin R => |y i|)).symm
    _ = ∏ i : Fin R, ∫ y : Fin R → ℝ, X i y ∂(Gaussian.gaussianPi R) := hprod
    _ = (∫ t : ℝ, |t| ^ (3 : ℕ) ∂(gaussianReal 0 (1 : NNReal))) ^ (R : ℕ) := by
          simp [hcoord]

private lemma headGaussianMonomial_fullOnePoint_eq_prod
    (R : ℕ) (y : Fin R → ℝ) :
    longCodePaperCoordinateHeadGaussianMonomial
        (q := 2) (R := R) R (fullOnePoint R) (gaussianInputOfFinTwo R y)
      = ∏ i : Fin R, y i := by
  have hsupp :
      ((longCodePaperCoordinateHeadGaussianSupport (q := 2) (R := R) R (fullOnePoint R)).image
        (longCodePaperGaussianEquiv 2 R)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injective _ (longCodePaperGaussianEquiv 2 R).injective]
    rw [card_longCodePaperCoordinateHeadGaussianSupport]
    simp [fullOnePoint, longCodePaperGaussianDim, longCodePaperGaussianIndex,
      LongCodePaperGaussianLabel, LongCodeValue]
  simpa [gaussianInputOfFinTwo, fullOnePoint] using
    calc
      longCodePaperCoordinateHeadGaussianMonomial
          (q := 2) (R := R) R (fullOnePoint R) (gaussianInputOfFinTwo R y)
        =
      Finset.prod
        (((longCodePaperCoordinateHeadGaussianSupport (q := 2) (R := R) R (fullOnePoint R)).image
          (longCodePaperGaussianEquiv 2 R)))
        (fun i => (gaussianInputOfFinTwo R y i : ℂ)) := by
          rw [longCodePaperCoordinateHeadGaussianMonomial_eq_prod_image]
      _ = ∏ x : Fin (longCodePaperGaussianDim 2 R), (gaussianInputOfFinTwo R y x : ℂ) := by
          simp [hsupp]
      _ = ∏ i : Fin R, (y i : ℂ) := by
          refine Fintype.prod_equiv (gaussianDimTwoEquiv R)
            (fun x : Fin (longCodePaperGaussianDim 2 R) => (gaussianInputOfFinTwo R y x : ℂ))
            (fun i : Fin R => (y i : ℂ)) ?_
          intro x
          simp [gaussianInputOfFinTwo, gaussianDimTwoEquiv]

private lemma norm_scaled_headGaussianMonomial_fullOnePoint_pow_three
    (R : ℕ) (η : ℝ) (y : Fin R → ℝ) :
    ‖(((η ^ R : ℝ) : ℂ) *
        longCodePaperCoordinateHeadGaussianMonomial
          (q := 2) (R := R) R (fullOnePoint R) (gaussianInputOfFinTwo R y))‖ ^ (3 : ℕ)
      =
    ((|η| ^ R) ^ (3 : ℕ)) * ((∏ i : Fin R, |y i|) ^ (3 : ℕ)) := by
  rw [headGaussianMonomial_fullOnePoint_eq_prod]
  rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod, abs_pow]
  ring_nf

private lemma gaussianInputOfFinTwo_symm_apply
    (R : ℕ) (z : Fin (longCodePaperGaussianDim 2 R) → ℝ) :
    gaussianInputOfFinTwo R (fun i => z ((gaussianDimTwoEquiv R).symm i)) = z := by
  funext x
  change z (((gaussianDimTwoEquiv R).symm) ((gaussianDimTwoEquiv R) x)) = z x
  simp

private lemma gaussianReal_Ioo_pos {x y : ℝ} (hxy : x < y) :
    0 < gaussianReal 0 1 (Set.Ioo x y) := by
  have h_ac : volume ≪ gaussianReal 0 1 :=
    gaussianReal_absolutelyContinuous' 0 (show (1 : NNReal) ≠ 0 by exact one_ne_zero)
  have h_vol_pos : 0 < volume (Set.Ioo x y) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)
  by_contra h_neg
  push Not at h_neg
  have h_zero : gaussianReal 0 1 (Set.Ioo x y) = 0 := le_antisymm h_neg zero_le
  exact h_vol_pos.ne' (h_ac h_zero)

private lemma gaussian_abs_first_moment_lt_one :
    ∫ t : ℝ, |t| ∂(gaussianReal 0 (1 : NNReal)) < 1 := by
  rw [Gaussian.gaussian_first_abs_moment]
  have hpi : (2 : ℝ) < Real.pi := by
    linarith [Real.pi_gt_three]
  have hfrac : 2 / Real.pi < 1 := by
    have hpi_pos : 0 < Real.pi := by positivity
    exact (div_lt_iff₀ hpi_pos).2 (by linarith)
  simpa using Real.sqrt_lt_sqrt (show 0 ≤ 2 / Real.pi by positivity) hfrac

private lemma gaussian_abs_third_moment_gt_one :
    1 < ∫ t : ℝ, |t| ^ (3 : ℕ) ∂(gaussianReal 0 (1 : NNReal)) := by
  let μ : Measure ℝ := gaussianReal 0 (1 : NNReal)
  have h_int1 : Integrable (fun t : ℝ => |t|) μ := by
    convert integrable_abs_rpow_gaussianReal (m := (1 : ℝ)) (by positivity) using 1
    funext t
    simp
  have h_int2 : Integrable (fun t : ℝ => |t| ^ (2 : ℕ)) μ := by
    convert integrable_abs_rpow_gaussianReal (m := (2 : ℝ)) (by positivity) using 1
    funext t
    simp [sq_abs]
  have h_int3 : Integrable (fun t : ℝ => |t| ^ (3 : ℕ)) μ := by
    convert integrable_abs_rpow_gaussianReal (m := (3 : ℝ)) (by positivity) using 1
    funext t
    simp
  have hpoint : ∀ t : ℝ, 2 * |t| ^ (2 : ℕ) ≤ |t| + |t| ^ (3 : ℕ) := by
    intro t
    have hsq : 0 ≤ |t| * (|t| - 1) ^ (2 : ℕ) := by positivity
    nlinarith
  have hint :
      ∫ t : ℝ, 2 * |t| ^ (2 : ℕ) ∂μ ≤ ∫ t : ℝ, |t| + |t| ^ (3 : ℕ) ∂μ := by
    refine integral_mono (h_int2.const_mul 2) (h_int1.add h_int3) ?_
    intro t
    exact hpoint t
  have hsq_mean :
      ∫ t : ℝ, |t| ^ (2 : ℕ) ∂μ = 1 := by
    simpa [sq_abs] using (gaussian_moments).2
  have hm1_lt :
      ∫ t : ℝ, |t| ∂μ < 1 := by
    simpa [μ] using gaussian_abs_first_moment_lt_one
  rw [integral_const_mul, hsq_mean, integral_add h_int1 h_int3] at hint
  nlinarith

theorem not_MooUniformQaryPaperCoordinateTailBasisGroupedHeadSupportComparisonAt_two_wolff :
    ¬ MooUniformQaryPaperCoordinateTailBasisGroupedHeadSupportComparisonAt 2 (mooPaperWolffEta 2) := by
  intro hcomp
  let η : ℝ := mooPaperWolffEta 2
  let m3 : ℝ := ∫ t : ℝ, |t| ^ (3 : ℕ) ∂(gaussianReal 0 (1 : NNReal))
  have hm3_gt : 1 < m3 := by
    simpa [m3] using gaussian_abs_third_moment_gt_one
  obtain ⟨R, hR⟩ := pow_unbounded_of_one_lt (Real.sqrt 2 + 2) hm3_gt
  let μx : Measure (LongCodePoint 2 (R + 1)) :=
    Measure.uniformOfFinset (Finset.univ : Finset (LongCodePoint 2 (R + 1)))
  let μz : Measure (Fin (longCodePaperGaussianDim 2 (R + 1)) → ℝ) :=
    Gaussian.gaussianPi (longCodePaperGaussianDim 2 (R + 1))
  let μ : Measure (LongCodePoint 2 (R + 1) × (Fin (longCodePaperGaussianDim 2 (R + 1)) → ℝ)) :=
    μx.prod μz
  let grouped : LongCodePoint 2 (R + 1) → ℝ := fun x =>
    (Finset.sum
      ((longCodePaperCoordinateTailDegreeSupport (q := 2) (R := R) (R + 1)).image
        (fun β =>
          longCodePaperCoordinateHeadGaussianSupport (q := 2) (R := R) (Fin.last R).1 β))
      (fun S =>
        ((η ^ S.card) ^ (2 : ℕ)) *
          Complex.normSq
            (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
              (q := 2) (R := R) η (R + 1) (Fin.last R) (deltaFullOneCoeff R) S x))) ^ (3 / 2 : ℝ)
  rcases hcomp (R := R) (d := R + 1) (k := Fin.last R) (deltaFullOneCoeff R) with
    ⟨hmem, hineq⟩
  have hgrouped_const :
      ∀ x : LongCodePoint 2 (R + 1),
        grouped x = ((η ^ R) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by
    intro x
    unfold grouped
    rw [Finset.sum_eq_single
      (longCodePaperCoordinateHeadGaussianSupport
        (q := 2) (R := R) (Fin.last R).1 (fullOnePoint R))]
    · rw [tailNoisyBlockSum_fullOnePoint_hit (R := R) (η := η) x]
      rw [headSupport_card_fullOnePoint_last]
      simp
    · intro S hS hne
      rw [tailNoisyBlockSum_fullOnePoint_miss (R := R) (η := η) S hne x]
      simp
    ·
      intro hnotmem
      have hmem :
          longCodePaperCoordinateHeadGaussianSupport
              (q := 2) (R := R) (Fin.last R).1 (fullOnePoint R)
            ∈
            Finset.image
              (fun β =>
                longCodePaperCoordinateHeadGaussianSupport
                  (q := 2) (R := R) (Fin.last R).1 β)
              (longCodePaperCoordinateTailDegreeSupport (q := 2) (R := R) (R + 1)) := by
        exact Finset.mem_image.mpr ⟨fullOnePoint R, fullOnePoint_mem_degreeSupport R, rfl⟩
      exact (hnotmem hmem).elim
  have hrhs :
      (Real.sqrt 2 + 2) * Probability.avg grouped =
        (Real.sqrt 2 + 2) * (((η ^ R) ^ (2 : ℕ)) ^ (3 / 2 : ℝ)) := by
    congr 1
    unfold Probability.avg
    simp [hgrouped_const]
  have hcube_eq :
      ∫ p : LongCodePoint 2 (R + 1) × (Fin (longCodePaperGaussianDim 2 (R + 1)) → ℝ),
          ‖longCodePaperCoordinateTailBasisSumC (q := 2) (R := R) (R + 1) (Fin.last R)
              (fun β => (((η ^ longCodeDegree (q := 2) β : ℝ) : ℂ) * deltaFullOneCoeff R β))
              p.1 p.2‖ ^ (3 : ℝ)
        ∂μ
        =
      (η ^ R) ^ (3 : ℕ) * (m3 ^ R) := by
    have hprod_repr :
        ∫ p : LongCodePoint 2 (R + 1) × (Fin (longCodePaperGaussianDim 2 (R + 1)) → ℝ),
            ‖longCodePaperCoordinateTailBasisSumC (q := 2) (R := R) (R + 1) (Fin.last R)
                (fun β => (((η ^ longCodeDegree (q := 2) β : ℝ) : ℂ) * deltaFullOneCoeff R β))
                p.1 p.2‖ ^ (3 : ℝ)
          ∂μ
          =
        Probability.avg (fun x : LongCodePoint 2 (R + 1) =>
          Gaussian.gaussianMean (longCodePaperGaussianDim 2 (R + 1))
            (fun z =>
              ‖longCodePaperCoordinateTailBasisSumC (q := 2) (R := R) (R + 1) (Fin.last R)
                  (fun β => (((η ^ longCodeDegree (q := 2) β : ℝ) : ℂ) * deltaFullOneCoeff R β))
                  x z‖ ^ (3 : ℕ))) := by
      symm
      rw [← integral_uniformOfFintype_eq_avg_counterexample
        (f := fun x : LongCodePoint 2 (R + 1) =>
          Gaussian.gaussianMean (longCodePaperGaussianDim 2 (R + 1))
            (fun z =>
              ‖longCodePaperCoordinateTailBasisSumC (q := 2) (R := R) (R + 1) (Fin.last R)
                  (fun β => (((η ^ longCodeDegree (q := 2) β : ℝ) : ℂ) * deltaFullOneCoeff R β))
                  x z‖ ^ (3 : ℕ)))]
      have hInt :
          Integrable
            (fun p : LongCodePoint 2 (R + 1) × (Fin (longCodePaperGaussianDim 2 (R + 1)) → ℝ) =>
              ‖longCodePaperCoordinateTailBasisSumC (q := 2) (R := R) (R + 1) (Fin.last R)
                  (fun β => (((η ^ longCodeDegree (q := 2) β : ℝ) : ℂ) * deltaFullOneCoeff R β))
                  p.1 p.2‖ ^ (3 : ℕ))
            μ := by
        rw [← memLp_one_iff_integrable]
        have hnorm :=
          hmem.norm_rpow (hp_ne_zero := by norm_num) (hp_ne_top := by norm_num)
        simpa using hnorm
      simpa [μx, μz, μ, Gaussian.gaussianMean, _root_.gaussianMean] using
        (MeasureTheory.integral_prod
          (μ := μx) (ν := μz)
          (f := fun p : LongCodePoint 2 (R + 1) × (Fin (longCodePaperGaussianDim 2 (R + 1)) → ℝ) =>
            ‖longCodePaperCoordinateTailBasisSumC (q := 2) (R := R) (R + 1) (Fin.last R)
                (fun β => (((η ^ longCodeDegree (q := 2) β : ℝ) : ℂ) * deltaFullOneCoeff R β))
                p.1 p.2‖ ^ (3 : ℕ))
          hInt).symm
    rw [hprod_repr]
    have hconst :
        ∀ x : LongCodePoint 2 (R + 1),
          Gaussian.gaussianMean (longCodePaperGaussianDim 2 (R + 1))
              (fun z =>
                ‖longCodePaperCoordinateTailBasisSumC (q := 2) (R := R) (R + 1) (Fin.last R)
                    (fun β => (((η ^ longCodeDegree (q := 2) β : ℝ) : ℂ) * deltaFullOneCoeff R β))
                    x z‖ ^ (3 : ℕ))
            =
          (η ^ R) ^ (3 : ℕ) * (m3 ^ R) := by
      intro x
      set n := longCodePaperGaussianDim 2 R with hn
      have hnR : n = R := by
        simp [hn, longCodePaperGaussianDim, longCodePaperGaussianIndex,
          LongCodePaperGaussianLabel, LongCodeValue]
      subst n
      let Gfin : (Fin R → ℝ) → ℂ := fun y =>
        Complex.ofReal
          (‖(((η ^ R : ℝ) : ℂ) *
              longCodePaperCoordinateHeadGaussianMonomial
                (q := 2) (R := R) R (fullOnePoint R) (gaussianInputOfFinTwo R y))‖ ^ (3 : ℕ))
      let Gdim : (Fin (longCodePaperGaussianDim 2 R) → ℝ) → ℂ := fun y =>
        Complex.ofReal
          (‖(((η ^ R : ℝ) : ℂ) *
              longCodePaperCoordinateHeadGaussianMonomial
                (q := 2) (R := R) R (fullOnePoint R) y)‖ ^ (3 : ℕ))
      have htail :
          Gaussian.gaussianMean (longCodePaperGaussianDim 2 (R + 1))
              (fun z =>
                ‖longCodePaperCoordinateTailBasisSumC (q := 2) (R := R) (R + 1) (Fin.last R)
                    (fun β => (((η ^ longCodeDegree (q := 2) β : ℝ) : ℂ) * deltaFullOneCoeff R β))
                    x z‖ ^ (3 : ℕ))
            = Gaussian.gaussianMean R
              (fun y =>
                ‖(((η ^ R : ℝ) : ℂ) *
                  longCodePaperCoordinateHeadGaussianMonomial
                      (q := 2) (R := R) R (fullOnePoint R) (gaussianInputOfFinTwo R y))‖ ^ (3 : ℕ)) := by
        have hreal :
            Integrable
              (fun y : Fin R → ℝ =>
                ‖(((η ^ R : ℝ) : ℂ) *
                    longCodePaperCoordinateHeadGaussianMonomial
                      (q := 2) (R := R) R (fullOnePoint R) (gaussianInputOfFinTwo R y))‖ ^ (3 : ℕ))
              (Gaussian.gaussianPi R) := by
          have hbase := integrable_absCubeProd_gaussianPi R
          have hscaled :
              Integrable
                (fun y : Fin R → ℝ =>
                  ((|η| ^ R) ^ (3 : ℕ)) * ((∏ i : Fin R, |y i|) ^ (3 : ℕ)))
                (Gaussian.gaussianPi R) := by
            simpa using hbase.const_mul ((|η| ^ R) ^ (3 : ℕ))
          refine hscaled.congr ?_
          filter_upwards with y
          rw [norm_scaled_headGaussianMonomial_fullOnePoint_pow_three (R := R) (η := η) y]
        have hIntR : Integrable Gfin (Gaussian.gaussianPi R) := by
          simpa [Gfin] using
            (hreal.ofReal :
              Integrable
                (fun y : Fin R → ℝ =>
                  Complex.ofReal
                    (‖(((η ^ R : ℝ) : ℂ) *
                        longCodePaperCoordinateHeadGaussianMonomial
                          (q := 2) (R := R) R (fullOnePoint R) (gaussianInputOfFinTwo R y))‖ ^
                      (3 : ℕ)))
                (Gaussian.gaussianPi R))
        have hGdim_point :
            Gdim = fun z : Fin (longCodePaperGaussianDim 2 R) → ℝ =>
              Gfin (fun i => z ((gaussianDimTwoEquiv R).symm i)) := by
          funext z
          unfold Gdim Gfin
          rw [gaussianInputOfFinTwo_symm_apply]
        have hGdim_int : Integrable Gdim (Gaussian.gaussianPi (longCodePaperGaussianDim 2 R)) := by
          have :=
            integrable_gaussianPi_comp_equiv_complex
              (e := gaussianDimTwoEquiv R) (F := Gfin) hIntR
          simpa [hGdim_point] using this
        have htailC :
            gaussianMeanC (longCodePaperGaussianDim 2 (R + 1))
              (fun z => Gdim (longCodePaperGaussianTail (q := 2) (R := R) (Fin.last R) z))
              =
            gaussianMeanC (longCodePaperGaussianDim 2 R) Gdim := by
          exact gaussianMeanC_longCodePaperGaussianTail_eq_of_integrable
            (q := 2) (R := R) (k := Fin.last R)
            (F := Gdim)
            hGdim_int
        have hGtransport :
            gaussianMeanC (longCodePaperGaussianDim 2 R) Gdim = gaussianMeanC R Gfin := by
          simpa [gaussianMeanC, hGdim_point] using
            (integral_gaussianPi_comp_equiv_complex
              (e := gaussianDimTwoEquiv R) (F := Gfin))
        have hpoint :
            ∀ z : Fin (longCodePaperGaussianDim 2 (R + 1)) → ℝ,
              Complex.ofReal
                (‖longCodePaperCoordinateTailBasisSumC (q := 2) (R := R) (R + 1) (Fin.last R)
                    (fun β => (((η ^ longCodeDegree (q := 2) β : ℝ) : ℂ) * deltaFullOneCoeff R β))
                    x z‖ ^ (3 : ℕ))
                =
              Gdim (longCodePaperGaussianTail (q := 2) (R := R) (Fin.last R) z) := by
          intro z
          unfold Gdim
          rw [tailBasisSum_fullOnePoint (R := R) (η := η) x z]
        have htailC_real :
            (Gaussian.gaussianMean (longCodePaperGaussianDim 2 (R + 1))
                (fun z =>
                  ‖longCodePaperCoordinateTailBasisSumC (q := 2) (R := R) (R + 1) (Fin.last R)
                      (fun β => (((η ^ longCodeDegree (q := 2) β : ℝ) : ℂ) * deltaFullOneCoeff R β))
                      x z‖ ^ (3 : ℕ)) : ℂ)
              =
            (Gaussian.gaussianMean R
                (fun y =>
                  ‖(((η ^ R : ℝ) : ℂ) *
                      longCodePaperCoordinateHeadGaussianMonomial
                        (q := 2) (R := R) R (fullOnePoint R) (gaussianInputOfFinTwo R y))‖ ^
                    (3 : ℕ)) : ℂ) := by
          have hleft :
              gaussianMeanC (longCodePaperGaussianDim 2 (R + 1))
                (fun z =>
                  Complex.ofReal
                    (‖longCodePaperCoordinateTailBasisSumC
                        (q := 2) (R := R) (R + 1) (Fin.last R)
                        (fun β =>
                          (((η ^ longCodeDegree (q := 2) β : ℝ) : ℂ) *
                            deltaFullOneCoeff R β))
                        x z‖ ^ (3 : ℕ)))
                =
              (Gaussian.gaussianMean (longCodePaperGaussianDim 2 (R + 1))
                (fun z =>
                  ‖longCodePaperCoordinateTailBasisSumC
                      (q := 2) (R := R) (R + 1) (Fin.last R)
                      (fun β =>
                        (((η ^ longCodeDegree (q := 2) β : ℝ) : ℂ) *
                          deltaFullOneCoeff R β))
                      x z‖ ^ (3 : ℕ)) : ℂ) := by
            simpa using
              (gaussianMeanC_ofReal
                (fun z : Fin (longCodePaperGaussianDim 2 (R + 1)) → ℝ =>
                  ‖longCodePaperCoordinateTailBasisSumC
                      (q := 2) (R := R) (R + 1) (Fin.last R)
                      (fun β =>
                        (((η ^ longCodeDegree (q := 2) β : ℝ) : ℂ) *
                          deltaFullOneCoeff R β))
                      x z‖ ^ (3 : ℕ)))
          have hright :
              gaussianMeanC R Gfin
                =
              (Gaussian.gaussianMean R
                (fun y =>
                  ‖(((η ^ R : ℝ) : ℂ) *
                      longCodePaperCoordinateHeadGaussianMonomial
                        (q := 2) (R := R) R (fullOnePoint R) (gaussianInputOfFinTwo R y))‖ ^
                    (3 : ℕ)) : ℂ) := by
            simpa [Gfin] using
              (gaussianMeanC_ofReal
                (fun y : Fin R → ℝ =>
                  ‖(((η ^ R : ℝ) : ℂ) *
                      longCodePaperCoordinateHeadGaussianMonomial
                        (q := 2) (R := R) R (fullOnePoint R) (gaussianInputOfFinTwo R y))‖ ^
                    (3 : ℕ)))
          calc
            (Gaussian.gaussianMean (longCodePaperGaussianDim 2 (R + 1))
                (fun z =>
                  ‖longCodePaperCoordinateTailBasisSumC (q := 2) (R := R) (R + 1) (Fin.last R)
                      (fun β => (((η ^ longCodeDegree (q := 2) β : ℝ) : ℂ) * deltaFullOneCoeff R β))
                      x z‖ ^ (3 : ℕ)) : ℂ)
                = gaussianMeanC (longCodePaperGaussianDim 2 (R + 1))
                    (fun z =>
                      Complex.ofReal
                        (‖longCodePaperCoordinateTailBasisSumC
                            (q := 2) (R := R) (R + 1) (Fin.last R)
                            (fun β =>
                              (((η ^ longCodeDegree (q := 2) β : ℝ) : ℂ) *
                                deltaFullOneCoeff R β))
                            x z‖ ^ (3 : ℕ))) := by
                    simpa using hleft.symm
            _ = gaussianMeanC (longCodePaperGaussianDim 2 (R + 1))
                  (fun z => Gdim (longCodePaperGaussianTail (q := 2) (R := R) (Fin.last R) z)) := by
                    exact gaussianMeanC_eq_of_pointwise hpoint
            _ = gaussianMeanC (longCodePaperGaussianDim 2 R) Gdim := htailC
            _ = gaussianMeanC R Gfin := hGtransport
            _ =
                (Gaussian.gaussianMean R
                  (fun y =>
                    ‖(((η ^ R : ℝ) : ℂ) *
                        longCodePaperCoordinateHeadGaussianMonomial
                          (q := 2) (R := R) R (fullOnePoint R) (gaussianInputOfFinTwo R y))‖ ^
                      (3 : ℕ)) : ℂ) := hright
        exact Complex.ofReal_injective htailC_real
      have hnorm :
          Gaussian.gaussianMean R
            (fun y : Fin R → ℝ =>
              ‖(((η ^ R : ℝ) : ℂ) *
                  longCodePaperCoordinateHeadGaussianMonomial
                    (q := 2) (R := R) R (fullOnePoint R) (gaussianInputOfFinTwo R y))‖ ^ (3 : ℕ))
            =
          (η ^ R) ^ (3 : ℕ) *
            Gaussian.gaussianMean R (fun y : Fin R → ℝ => ((∏ i : Fin R, |y i|) ^ (3 : ℕ) : ℝ)) := by
        have hη_nonneg : 0 ≤ η := le_of_lt (mooPaperWolffEta_pos 2)
        unfold Gaussian.gaussianMean _root_.gaussianMean
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards with y
        rw [norm_scaled_headGaussianMonomial_fullOnePoint_pow_three (R := R) (η := η) y]
        simp [abs_of_nonneg hη_nonneg]
      rw [htail, hnorm, gaussianMean_prod_abs_eq_moment_pow]
    have hfun :
        (fun x : LongCodePoint 2 (R + 1) =>
          Gaussian.gaussianMean (longCodePaperGaussianDim 2 (R + 1))
            (fun z =>
              ‖longCodePaperCoordinateTailBasisSumC (q := 2) (R := R) (R + 1) (Fin.last R)
                  (fun β => (((η ^ longCodeDegree (q := 2) β : ℝ) : ℂ) * deltaFullOneCoeff R β))
                  x z‖ ^ (3 : ℕ)))
          =
        fun _ : LongCodePoint 2 (R + 1) => (η ^ R) ^ (3 : ℕ) * (m3 ^ R) := by
      funext x
      exact hconst x
    rw [hfun, Probability.avg_const]
  have hη_pos : 0 < η := mooPaperWolffEta_pos 2
  have hηpow :
      (((η ^ R) ^ (2 : ℕ)) ^ (3 / 2 : ℝ)) = (η ^ R) ^ (3 : ℕ) := by
    have hηR_nonneg : 0 ≤ η ^ R := by positivity
    calc
      (((η ^ R) ^ (2 : ℕ)) ^ (3 / 2 : ℝ))
          = ((η ^ R : ℝ) ^ (2 : ℝ)) ^ (3 / 2 : ℝ) := by
              congr 1
              symm
              exact Real.rpow_natCast (η ^ R) 2
      _ = (η ^ R : ℝ) ^ ((2 : ℝ) * (3 / 2 : ℝ)) := by
              rw [Real.rpow_mul hηR_nonneg]
      _ = (η ^ R : ℝ) ^ (3 : ℝ) := by
              have hmul : ((2 : ℝ) * (3 / 2 : ℝ)) = 3 := by norm_num
              rw [hmul]
      _ = (η ^ R) ^ (3 : ℕ) := by simp
  have hfinal :
      (η ^ R) ^ (3 : ℕ) * m3 ^ R ≤ (Real.sqrt 2 + 2) * (η ^ R) ^ (3 : ℕ) := by
    calc
      (η ^ R) ^ (3 : ℕ) * m3 ^ R
        = ∫ p : LongCodePoint 2 (R + 1) × (Fin (longCodePaperGaussianDim 2 (R + 1)) → ℝ),
            ‖longCodePaperCoordinateTailBasisSumC (q := 2) (R := R) (R + 1) (Fin.last R)
                (fun β => (((η ^ longCodeDegree (q := 2) β : ℝ) : ℂ) * deltaFullOneCoeff R β))
                p.1 p.2‖ ^ (3 : ℝ)
          ∂μ := by symm; exact hcube_eq
      _ ≤ (Real.sqrt 2 + 2) * Probability.avg grouped := hineq
      _ = (Real.sqrt 2 + 2) * (η ^ R) ^ (3 : ℕ) := by rw [hrhs, hηpow]
  have hηpow_pos : 0 < (η ^ R) ^ (3 : ℕ) := by positivity
  have hstrict :
      (Real.sqrt 2 + 2) * (η ^ R) ^ (3 : ℕ) < (η ^ R) ^ (3 : ℕ) * m3 ^ R := by
    have := mul_lt_mul_of_pos_left hR hηpow_pos
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  exact (not_lt_of_ge hfinal) hstrict

end

end UniqueGames.ConstantRegime
