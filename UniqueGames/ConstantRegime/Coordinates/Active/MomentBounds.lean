import Gaussian.Linear.Moment
import UniqueGames.LongCodeMOO.Coordinates.Active.ComplexSqMass
import UniqueGames.ConstantRegime.Coordinates.GaussianResamplingReduction

/-!
# UniqueGames.ConstantRegime.Coordinates.Active.MomentBounds

Corrected cubic-moment reductions for the paper-coordinate active block.

The historical paper-coordinate route tried to identify the real active square mass with the
complex label square mass.  That identity is false in general.  What survives honestly is:

* the discrete active block is controlled by the real square mass, and hence by the complex
  `normSq` mass;
* after conditioning on the inactive Gaussian variables, the active Gaussian block is a linear
  Gaussian form whose variance is bounded by the same complex `normSq` mass.

This file packages those two reductions without reintroducing the false square-mass bridge.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

def longCodePaperCoordinateActiveLabelNormSqMass
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℝ :=
  ∑ a : LongCodePaperGaussianLabel q,
    Complex.normSq
      (longCodePaperCoordinateGaussianLabelCoeffC (q := q) (R := R) γ d k h a x z)

lemma longCodePaperCoordinateActiveLabelNormSqMass_nonneg
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    0 ≤ longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x z := by
  unfold longCodePaperCoordinateActiveLabelNormSqMass
  exact Finset.sum_nonneg fun a _ => Complex.normSq_nonneg _

lemma sq_longCodePaperCoordinateGaussianLabelCoeff_le_normSq
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (a : LongCodePaperGaussianLabel q)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    (longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z) ^ (2 : ℕ)
      ≤
    Complex.normSq
      (longCodePaperCoordinateGaussianLabelCoeffC (q := q) (R := R) γ d k h a x z) := by
  let c : ℂ :=
    longCodePaperCoordinateGaussianLabelCoeffC (q := q) (R := R) γ d k h a x z
  have him_nonneg : 0 ≤ (Complex.im c) ^ (2 : ℕ) := by positivity
  have hnorm : Complex.normSq c = (Complex.re c) ^ (2 : ℕ) + (Complex.im c) ^ (2 : ℕ) := by
    simp [Complex.normSq, pow_two]
  have hle : (Complex.re c) ^ (2 : ℕ) ≤ Complex.normSq c := by
    rw [hnorm]
    linarith
  simpa [c, longCodePaperCoordinateGaussianLabelCoeff] using hle

theorem sum_sq_longCodePaperCoordinateGaussianLabelCoeff_le_activeLabelNormSqMass
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    ∑ a : LongCodePaperGaussianLabel q,
      (longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z) ^ (2 : ℕ)
      ≤
    longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x z := by
  unfold longCodePaperCoordinateActiveLabelNormSqMass
  exact Finset.sum_le_sum fun a _ =>
    sq_longCodePaperCoordinateGaussianLabelCoeff_le_normSq
      (q := q) (R := R) γ d k h a x z

theorem sum_sq_longCodePaperCoordinateDiscreteRealCoeff_le_activeLabelNormSqMass
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    ∑ u : LongCodePaperRealCoord q,
      (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z u) ^ (2 : ℕ)
      ≤
    longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x z := by
  simpa [longCodePaperCoordinateActiveLabelNormSqMass] using
    sum_sq_longCodePaperCoordinateDiscreteRealCoeff_le_sum_normSq_labelCoeffC
      (q := q) (R := R) γ d k h x z

theorem longCodePaperCoordinateDiscreteCubicMajorant_le_sqrt_q_mul_activeLabelNormSqMass_rpow_threeHalves
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperCoordinateDiscreteCubicMajorant (q := q) (R := R) γ d k h x z
      ≤
    Real.sqrt q *
      (longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x z) ^
        (3 / 2 : ℝ) := by
  let c : LongCodePaperRealCoord q → ℝ :=
    longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z
  have hq_pos : 0 < (q : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hq_rpow_pos : 0 < (q : ℝ) ^ (1 / 6 : ℝ) := by
    exact Real.rpow_pos_of_pos hq_pos (1 / 6 : ℝ)
  have hblock :
      longCodePaperCoordinateDiscreteCubicMajorant (q := q) (R := R) γ d k h x z
        =
      Probability.avg (fun a : LongCodeValue q =>
        |longCodePaperRealCoordLinearCombo (q := q) c a| ^ (3 : ℕ)) := by
    unfold longCodePaperCoordinateDiscreteCubicMajorant c
    refine Probability.avg_eq_of_const ?_
    intro a
    rw [longCodePaperCoordinateDiscreteBlock_update_eq_sum_realCoords
      (q := q) (R := R) γ d k h x z a]
    rfl
  have hcubic_scaled := mooUniformQaryPaperRealCoordLocalHypercontractive_wolff_eighth (q := q) c
  have hη :
      (1 / (2 * (q : ℝ) ^ (1 / 6 : ℝ))) ≠ 0 := by
    have hden : (2 * (q : ℝ) ^ (1 / 6 : ℝ)) ≠ 0 := by
      exact ne_of_gt (mul_pos (by norm_num) hq_rpow_pos)
    exact one_div_ne_zero hden
  have hsq_nonneg :
      0 ≤ ∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ) := by
    exact Finset.sum_nonneg fun u _ => by positivity
  have hη_nonneg :
      0 ≤ 1 / (2 * (q : ℝ) ^ (1 / 6 : ℝ)) := by
    positivity
  have hrewrite :
      Probability.avg (fun a : LongCodeValue q =>
        |longCodePaperRealCoordLinearCombo (q := q)
          (fun u => (1 / (2 * (q : ℝ) ^ (1 / 6 : ℝ))) * c u) a| ^ (3 : ℕ))
        =
      (1 / (2 * (q : ℝ) ^ (1 / 6 : ℝ))) ^ (3 : ℕ) *
        Probability.avg (fun a : LongCodeValue q =>
          |longCodePaperRealCoordLinearCombo (q := q) c a| ^ (3 : ℕ)) := by
    calc
      Probability.avg (fun a : LongCodeValue q =>
          |longCodePaperRealCoordLinearCombo (q := q)
            (fun u => (1 / (2 * (q : ℝ) ^ (1 / 6 : ℝ))) * c u) a| ^ (3 : ℕ))
        =
      Probability.avg (fun a : LongCodeValue q =>
        |(1 / (2 * (q : ℝ) ^ (1 / 6 : ℝ))) *
            longCodePaperRealCoordLinearCombo (q := q) c a| ^ (3 : ℕ)) := by
          refine Probability.avg_eq_of_const ?_
          intro a
          rw [longCodePaperRealCoordLinearCombo_smul]
      _ =
      Probability.avg (fun a : LongCodeValue q =>
        ((1 / (2 * (q : ℝ) ^ (1 / 6 : ℝ))) ^ (3 : ℕ)) *
          |longCodePaperRealCoordLinearCombo (q := q) c a| ^ (3 : ℕ)) := by
          refine Probability.avg_eq_of_const ?_
          intro a
          rw [abs_mul, abs_of_nonneg hη_nonneg]
          ring
      _ =
      (1 / (2 * (q : ℝ) ^ (1 / 6 : ℝ))) ^ (3 : ℕ) *
        Probability.avg (fun a : LongCodeValue q =>
          |longCodePaperRealCoordLinearCombo (q := q) c a| ^ (3 : ℕ)) := by
          rw [Probability.avg_mul_left]
  have hconst :
      ((1 / (2 * (q : ℝ) ^ (1 / 6 : ℝ))) ^ (3 : ℕ))⁻¹ * (1 / 8 : ℝ)
        = Real.sqrt q := by
    have hpow :
        ((q : ℝ) ^ (1 / 6 : ℝ)) ^ (3 : ℕ) = Real.sqrt q := by
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_mul]
      · rw [Real.sqrt_eq_rpow]
        congr 1
        norm_num
      · positivity
    have hden_pos : 0 < 2 * (q : ℝ) ^ (1 / 6 : ℝ) := by
      exact mul_pos (by norm_num) hq_rpow_pos
    have hden_nonzero : (2 * (q : ℝ) ^ (1 / 6 : ℝ)) ≠ 0 := ne_of_gt hden_pos
    calc
      ((1 / (2 * (q : ℝ) ^ (1 / 6 : ℝ))) ^ (3 : ℕ))⁻¹ * (1 / 8 : ℝ)
          = (2 * (q : ℝ) ^ (1 / 6 : ℝ)) ^ (3 : ℕ) * (1 / 8 : ℝ) := by
              field_simp [hden_nonzero]
      _ = (8 * ((q : ℝ) ^ (1 / 6 : ℝ)) ^ (3 : ℕ)) * (1 / 8 : ℝ) := by
            ring_nf
      _ = ((q : ℝ) ^ (1 / 6 : ℝ)) ^ (3 : ℕ) := by ring
      _ = Real.sqrt q := hpow
  have hsq_bound :
      (∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ)) ^ (3 / 2 : ℝ)
        ≤
      (longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x z) ^
        (3 / 2 : ℝ) := by
    have hle :=
      sum_sq_longCodePaperCoordinateDiscreteRealCoeff_le_activeLabelNormSqMass
        (q := q) (R := R) γ d k h x z
    exact Real.rpow_le_rpow hsq_nonneg hle (by positivity)
  rw [hblock]
  have hscaled :
      ((1 / (2 * (q : ℝ) ^ (1 / 6 : ℝ))) ^ (3 : ℕ)) *
        Probability.avg (fun a : LongCodeValue q =>
          |longCodePaperRealCoordLinearCombo (q := q) c a| ^ (3 : ℕ))
        ≤
      (1 / 8 : ℝ) * (∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by
    rw [← hrewrite]
    exact hcubic_scaled
  have hmain :
      Probability.avg (fun a : LongCodeValue q =>
        |longCodePaperRealCoordLinearCombo (q := q) c a| ^ (3 : ℕ))
        ≤
      Real.sqrt q *
        (∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by
    have hη3 : ((1 / (2 * (q : ℝ) ^ (1 / 6 : ℝ))) ^ (3 : ℕ)) ≠ 0 := by
      exact pow_ne_zero 3 hη
    have hcancel :
        ((1 / (2 * (q : ℝ) ^ (1 / 6 : ℝ))) ^ (3 : ℕ))⁻¹ *
            ((1 / (2 * (q : ℝ) ^ (1 / 6 : ℝ))) ^ (3 : ℕ))
          = 1 := by
      field_simp [hη3]
    calc
      Probability.avg (fun a : LongCodeValue q =>
          |longCodePaperRealCoordLinearCombo (q := q) c a| ^ (3 : ℕ))
        =
      (((1 / (2 * (q : ℝ) ^ (1 / 6 : ℝ))) ^ (3 : ℕ))⁻¹ *
          ((1 / (2 * (q : ℝ) ^ (1 / 6 : ℝ))) ^ (3 : ℕ))) *
        Probability.avg (fun a : LongCodeValue q =>
          |longCodePaperRealCoordLinearCombo (q := q) c a| ^ (3 : ℕ)) := by
            rw [hcancel, one_mul]
      _ =
      ((1 / (2 * (q : ℝ) ^ (1 / 6 : ℝ))) ^ (3 : ℕ))⁻¹ *
        (((1 / (2 * (q : ℝ) ^ (1 / 6 : ℝ))) ^ (3 : ℕ)) *
          Probability.avg (fun a : LongCodeValue q =>
            |longCodePaperRealCoordLinearCombo (q := q) c a| ^ (3 : ℕ))) := by
            ring
      _ ≤
      (((1 / (2 * (q : ℝ) ^ (1 / 6 : ℝ))) ^ (3 : ℕ))⁻¹ * (1 / 8 : ℝ)) *
        (∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by
            have hηinv_nonneg :
                0 ≤ ((1 / (2 * (q : ℝ) ^ (1 / 6 : ℝ))) ^ (3 : ℕ))⁻¹ := by
              positivity
            simpa [mul_assoc, mul_left_comm, mul_comm] using
              (mul_le_mul_of_nonneg_left hscaled hηinv_nonneg)
      _ = Real.sqrt q *
          (∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by
            rw [hconst]
  simpa [c] using le_trans hmain (mul_le_mul_of_nonneg_left hsq_bound (by positivity))

theorem gaussianMean_abs_longCodePaperCoordinateGaussianBlock_splitAssemble_le_two_mul_activeLabelNormSqMass_rpow_threeHalves
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    (∫ ya : LongCodePaperGaussianLabel q → ℝ,
      |longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) k ya yr)| ^ (3 : ℕ)
      ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)))
      ≤
    2 *
      (longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) ^
        (3 / 2 : ℝ) := by
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
  let n := Fintype.card (LongCodePaperGaussianLabel q)
  let e : LongCodePaperGaussianLabel q ≃ Fin n :=
    Fintype.equivFin (LongCodePaperGaussianLabel q)
  let c : LongCodePaperGaussianLabel q → ℝ := fun a =>
    longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z0
  let aFin : Fin n → ℝ := fun i => c (e.symm i)
  have hsplit :
      ∀ ya : LongCodePaperGaussianLabel q → ℝ,
        longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) k ya yr)
          =
        ∑ a : LongCodePaperGaussianLabel q, c a * ya a := by
    intro ya
    rw [longCodePaperCoordinateGaussianBlock_eq_sum_labels (q := q) (R := R) γ d k h x]
    refine Finset.sum_congr rfl ?_
    intro a ha
    rw [longCodePaperCoordinateGaussianLabelCoeff_splitAssemble_eq_zeroActive
      (q := q) (R := R) γ d k h a x ya yr]
    rw [longCodePaperGaussianSplitAssemble_apply_active (q := q) (R := R) k ya yr a]
  have hleft :
      (∫ ya : LongCodePaperGaussianLabel q → ℝ,
        |longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) k ya yr)| ^ (3 : ℕ)
        ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)))
        =
      _root_.gaussianMean n (fun y => |Gaussian.linearFunctional aFin y| ^ (3 : ℕ)) := by
    calc
      (∫ ya : LongCodePaperGaussianLabel q → ℝ,
        |longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) k ya yr)| ^ (3 : ℕ)
        ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)))
          =
      (∫ ya : LongCodePaperGaussianLabel q → ℝ,
        |∑ a : LongCodePaperGaussianLabel q, c a * ya a| ^ (3 : ℕ)
        ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1))) := by
            refine integral_congr_ae ?_
            filter_upwards with ya
            rw [hsplit ya]
      _ =
      (∫ y : Fin n → ℝ,
        |∑ a : LongCodePaperGaussianLabel q, c a * y (e a)| ^ (3 : ℕ)
        ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1))) := by
          simpa [e] using
            (integral_gaussianPi_comp_equiv
              (e := e)
              (F := fun y : Fin n → ℝ =>
                |∑ a : LongCodePaperGaussianLabel q, c a * y (e a)| ^ (3 : ℕ)))
      _ =
      _root_.gaussianMean n (fun y => |∑ i : Fin n, aFin i * y i| ^ (3 : ℕ)) := by
          unfold _root_.gaussianMean
          refine integral_congr_ae ?_
          filter_upwards with y
          congr 1
          congr 1
          symm
          exact Fintype.sum_equiv e.symm
            (fun i : Fin n => aFin i * y i)
            (fun a : LongCodePaperGaussianLabel q => c a * y (e a))
            (by
              intro i
              simp [aFin, c])
      _ =
      _root_.gaussianMean n (fun y => |Gaussian.linearFunctional aFin y| ^ (3 : ℕ)) := by
          simp [Gaussian.linearFunctional]
  have hsq_nonneg :
      0 ≤ ∑ a : LongCodePaperGaussianLabel q, (c a) ^ (2 : ℕ) := by
    exact Finset.sum_nonneg fun a _ => by positivity
  have hsq_bound :
      ∑ a : LongCodePaperGaussianLabel q, (c a) ^ (2 : ℕ)
        ≤
      longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x z0 := by
    simpa [c, z0] using
      sum_sq_longCodePaperCoordinateGaussianLabelCoeff_le_activeLabelNormSqMass
        (q := q) (R := R) γ d k h x z0
  have hmoment :=
    Gaussian.gaussianMean_abs_linearFunctional_pow_three_le_two_mul aFin
  rw [hleft]
  calc
    _root_.gaussianMean n (fun y => |Gaussian.linearFunctional aFin y| ^ (3 : ℕ))
      ≤
    2 * (∑ i : Fin n, (aFin i) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := hmoment
    _ =
    2 * (∑ a : LongCodePaperGaussianLabel q, (c a) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by
        congr 2
        exact Fintype.sum_equiv e.symm
          (fun i : Fin n => (aFin i) ^ (2 : ℕ))
          (fun a : LongCodePaperGaussianLabel q => (c a) ^ (2 : ℕ))
          (by
            intro i
            simp [aFin, c])
    _ ≤
    2 * (longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x z0) ^
      (3 / 2 : ℝ) := by
        gcongr

end

end UniqueGames.ConstantRegime
