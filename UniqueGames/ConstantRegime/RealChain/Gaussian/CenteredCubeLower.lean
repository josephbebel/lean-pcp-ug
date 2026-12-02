import UniqueGames.LongCodeMOO.Coordinates.Join23
import UniqueGames.LongCodeMOO.RealChain.CommonApprox
import UniqueGames.LongCodeMOO.Gaussian.LinearIntegrable

/-!
# UniqueGames.ConstantRegime.RealChain.Gaussian.CenteredCubeLower

Pointwise centered cube lower bounds for the corrected real Gaussian block.

The analytic local step below the selected-`lam`, fixed-`γ` quadratic route is the centered
inequality

`E |Q + G|^3 - |Q|^3 ≥ 3 * |Q| * E[G^2]`

for the corrected real Gaussian block `G`.  This file proves that generic lower bound for
`longCodePaperRealGaussianBlock`, and then specializes it to the corrected paper real chain.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

lemma gaussianMean_comp_neg
    (n : ℕ)
    (F : (Fin n → ℝ) → ℝ) :
    Gaussian.gaussianMean n (fun z => F (fun i => -z i)) = Gaussian.gaussianMean n F := by
  classical
  let μ : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrRight (fun _ : Fin n => MeasurableEquiv.neg ℝ)
  have hmap : MeasureTheory.Measure.map e μ = μ := by
    have hpi :
        MeasureTheory.Measure.map (fun x i => -(x i))
            (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) =
          MeasureTheory.Measure.pi
            (fun _ : Fin n =>
              MeasureTheory.Measure.map (fun x => -x) (ProbabilityTheory.gaussianReal 0 1)) := by
      simpa using
        (MeasureTheory.Measure.pi_map_pi
          (μ := fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
          (f := fun _ : Fin n => (fun x : ℝ => -x))
          (hf := fun _ => (measurable_neg : Measurable fun x : ℝ => -x).aemeasurable))
    have hcoord :
        (fun _ : Fin n =>
          MeasureTheory.Measure.map (fun x => -x) (ProbabilityTheory.gaussianReal 0 1))
          =
        fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1 := by
      funext _i
      simpa using
        (ProbabilityTheory.gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : NNReal)))
    have he : (fun x : Fin n → ℝ => e x) = (fun x : Fin n → ℝ => fun i => -x i) := by
      funext x i
      rfl
    simpa [μ, he, hcoord] using hpi
  have hmp : MeasureTheory.MeasurePreserving e μ μ := by
    refine ⟨e.measurable, ?_⟩
    simp [hmap]
  have hint :=
    (MeasureTheory.MeasurePreserving.integral_comp' (μ := μ) (ν := μ) hmp (g := F))
  have he' : (fun x : Fin n → ℝ => F (e x)) = fun z => F (fun i => -z i) := by
    funext z
    rfl
  simpa [Gaussian.gaussianMean, _root_.gaussianMean, μ, he'] using hint

lemma two_mul_pow_three_add_six_mul_mul_sq_le_abs_add_pow_three_add_abs_sub_pow_three_of_nonneg
    {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) :
    2 * a ^ (3 : ℕ) + (z ^ (2 : ℕ)) * (6 * a)
      ≤
    |a + z| ^ (3 : ℕ) + |a - z| ^ (3 : ℕ) := by
  by_cases hza : z ≤ a
  · have haz : 0 ≤ a - z := by linarith
    rw [abs_of_nonneg (by linarith : 0 ≤ a + z), abs_of_nonneg haz]
    nlinarith
  · have haz : a - z ≤ 0 := by linarith
    rw [abs_of_nonneg (by linarith : 0 ≤ a + z), abs_of_nonpos haz]
    have hzage : 0 ≤ z - a := by linarith
    have hcube : 0 ≤ (z - a) ^ (3 : ℕ) := by positivity
    nlinarith [hcube]

lemma two_mul_pow_three_add_six_mul_mul_sq_le_abs_add_pow_three_add_abs_sub_pow_three
    {a z : ℝ} (ha : 0 ≤ a) :
    2 * a ^ (3 : ℕ) + (z ^ (2 : ℕ)) * (6 * a)
      ≤
    |a + z| ^ (3 : ℕ) + |a - z| ^ (3 : ℕ) := by
  by_cases hz : 0 ≤ z
  · exact
      two_mul_pow_three_add_six_mul_mul_sq_le_abs_add_pow_three_add_abs_sub_pow_three_of_nonneg
        ha hz
  · have hz' : 0 ≤ -z := by linarith
    simpa [pow_two, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      two_mul_pow_three_add_six_mul_mul_sq_le_abs_add_pow_three_add_abs_sub_pow_three_of_nonneg
        (a := a) (z := -z) ha hz'

lemma longCodePaperRealGaussianBlock_eq_linearFunctional_centered
    {q : ℕ} [NeZero q]
    (c : LongCodePaperRealCoord q → ℝ)
    (y : Fin (longCodePaperRealActiveGaussianDim q) → ℝ) :
    longCodePaperRealGaussianBlock (q := q) c y
      =
    Gaussian.linearFunctional
      (fun j : Fin (longCodePaperRealActiveGaussianDim q) =>
        c ((longCodePaperRealActiveGaussianEquiv q).symm j)) y := by
  unfold longCodePaperRealGaussianBlock Gaussian.linearFunctional
  exact Fintype.sum_equiv (longCodePaperRealActiveGaussianEquiv q)
    (fun u : LongCodePaperRealCoord q =>
      c u * y ((longCodePaperRealActiveGaussianEquiv q) u))
    (fun j : Fin (longCodePaperRealActiveGaussianDim q) =>
      c ((longCodePaperRealActiveGaussianEquiv q).symm j) * y j)
    (by
      intro u
      simp)

lemma longCodePaperRealGaussianBlock_eq_linearCombo
    {q : ℕ} [NeZero q]
    (c : LongCodePaperRealCoord q → ℝ)
    (y : Fin (longCodePaperRealActiveGaussianDim q) → ℝ) :
    longCodePaperRealGaussianBlock (q := q) c y
      =
    longCodePaperRealGaussianLinearCombo (q := q) c y := by
  rfl

lemma longCodePaperRealGaussianBlock_neg
    {q : ℕ} [NeZero q]
    (c : LongCodePaperRealCoord q → ℝ)
    (y : Fin (longCodePaperRealActiveGaussianDim q) → ℝ) :
    longCodePaperRealGaussianBlock (q := q) c (fun j => -y j)
      =
    -longCodePaperRealGaussianBlock (q := q) c y := by
  unfold longCodePaperRealGaussianBlock
  simp

lemma integrable_sq_longCodePaperRealGaussianBlock
    {q : ℕ} [NeZero q]
    (c : LongCodePaperRealCoord q → ℝ) :
    Integrable
      (fun y : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
        (longCodePaperRealGaussianBlock (q := q) c y) ^ (2 : ℕ))
      (Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)) := by
  let a : Fin (longCodePaperRealActiveGaussianDim q) → ℝ := fun j =>
    c ((longCodePaperRealActiveGaussianEquiv q).symm j)
  refine (Gaussian.integrable_sq_linearFunctional a).congr ?_
  filter_upwards with y
  rw [longCodePaperRealGaussianBlock_eq_linearFunctional_centered (q := q) c y]

lemma integrable_abs_const_add_longCodePaperRealGaussianBlock_pow_three
    {q : ℕ} [NeZero q]
    (a0 : ℝ)
    (c : LongCodePaperRealCoord q → ℝ) :
    Integrable
      (fun y : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
        |a0 + longCodePaperRealGaussianBlock (q := q) c y| ^ (3 : ℕ))
      (Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)) := by
  let n := longCodePaperRealActiveGaussianDim q
  let a : Fin n → ℝ := fun j => c ((longCodePaperRealActiveGaussianEquiv q).symm j)
  have hlin :
      Integrable
        (fun y : Fin n → ℝ => |longCodePaperRealGaussianBlock (q := q) c y| ^ (3 : ℕ))
        (Gaussian.gaussianPi n) := by
    refine (Gaussian.integrable_abs_linearFunctional_pow_three a).congr ?_
    filter_upwards with y
    rw [longCodePaperRealGaussianBlock_eq_linearFunctional_centered (q := q) c y]
  have hconst :
      Integrable
        (fun _ : Fin n → ℝ => 4 * |a0| ^ (3 : ℕ))
        (Gaussian.gaussianPi n) := by
    exact integrable_const (c := 4 * |a0| ^ (3 : ℕ))
  have hdom :
      Integrable
        (fun y : Fin n → ℝ =>
          4 * |a0| ^ (3 : ℕ) +
            4 * |longCodePaperRealGaussianBlock (q := q) c y| ^ (3 : ℕ))
        (Gaussian.gaussianPi n) := by
    refine (hconst.add (hlin.const_mul 4)).congr ?_
    filter_upwards with y
    rfl
  have hblock_meas :
      Measurable (fun y : Fin n → ℝ => longCodePaperRealGaussianBlock (q := q) c y) := by
    simpa [longCodePaperRealGaussianBlock] using
      (Finset.measurable_sum (s := Finset.univ) fun u _ =>
        (measurable_const.mul
          (measurable_pi_apply ((longCodePaperRealActiveGaussianEquiv q) u))))
  have hmeas :
      Measurable
        (fun y : Fin n → ℝ =>
          |a0 + longCodePaperRealGaussianBlock (q := q) c y| ^ (3 : ℕ)) := by
    exact ((measurable_const.add hblock_meas).abs.pow_const 3)
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with y
  have hbound :=
    Gaussian.abs_add_pow_three_le_four a0 (longCodePaperRealGaussianBlock (q := q) c y)
  rw [Real.norm_eq_abs,
    abs_of_nonneg
      (show 0 ≤ |a0 + longCodePaperRealGaussianBlock (q := q) c y| ^ (3 : ℕ) by
        positivity)]
  nlinarith

lemma gaussianMean_abs_const_sub_longCodePaperRealGaussianBlock_pow_three_eq
    {q : ℕ} [NeZero q]
    (a0 : ℝ)
    (c : LongCodePaperRealCoord q → ℝ) :
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun y => |a0 - longCodePaperRealGaussianBlock (q := q) c y| ^ (3 : ℕ))
      =
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun y => |a0 + longCodePaperRealGaussianBlock (q := q) c y| ^ (3 : ℕ)) := by
  calc
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun y => |a0 - longCodePaperRealGaussianBlock (q := q) c y| ^ (3 : ℕ))
      =
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun y => |a0 - longCodePaperRealGaussianBlock (q := q) c (fun i => -y i)| ^ (3 : ℕ)) := by
          symm
          exact gaussianMean_comp_neg
            (longCodePaperRealActiveGaussianDim q)
            (fun y => |a0 - longCodePaperRealGaussianBlock (q := q) c y| ^ (3 : ℕ))
    _ =
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun y => |a0 + longCodePaperRealGaussianBlock (q := q) c y| ^ (3 : ℕ)) := by
          refine Gaussian.gaussianMean_eq_of_pointwise ?_
          intro y
          rw [longCodePaperRealGaussianBlock_neg (q := q) c y]
          simp [sub_eq_add_neg]

lemma gaussianMean_abs_const_add_longCodePaperRealGaussianBlock_pow_three_eq_neg_const
    {q : ℕ} [NeZero q]
    (a0 : ℝ)
    (c : LongCodePaperRealCoord q → ℝ) :
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun y => |a0 + longCodePaperRealGaussianBlock (q := q) c y| ^ (3 : ℕ))
      =
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun y => |-a0 + longCodePaperRealGaussianBlock (q := q) c y| ^ (3 : ℕ)) := by
  calc
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun y => |a0 + longCodePaperRealGaussianBlock (q := q) c y| ^ (3 : ℕ))
      =
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun y => |a0 + longCodePaperRealGaussianBlock (q := q) c (fun i => -y i)| ^ (3 : ℕ)) := by
          symm
          exact gaussianMean_comp_neg
            (longCodePaperRealActiveGaussianDim q)
            (fun y => |a0 + longCodePaperRealGaussianBlock (q := q) c y| ^ (3 : ℕ))
    _ =
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun y => |-a0 + longCodePaperRealGaussianBlock (q := q) c y| ^ (3 : ℕ)) := by
          refine Gaussian.gaussianMean_eq_of_pointwise ?_
          intro y
          rw [longCodePaperRealGaussianBlock_neg (q := q) c y]
          have hsign :
              a0 + -longCodePaperRealGaussianBlock (q := q) c y
                =
              -(-a0 + longCodePaperRealGaussianBlock (q := q) c y) := by
            ring
          rw [hsign, abs_neg]

theorem
    gaussianMean_abs_const_add_longCodePaperRealGaussianBlock_pow_three_ge_nonneg_base_cube_add_three_mul_sq
    {q : ℕ} [NeZero q]
    (a0 : ℝ)
    (ha0 : 0 ≤ a0)
    (c : LongCodePaperRealCoord q → ℝ) :
    a0 ^ (3 : ℕ) + 3 * a0 * (∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ))
      ≤
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun y => |a0 + longCodePaperRealGaussianBlock (q := q) c y| ^ (3 : ℕ)) := by
  let n := longCodePaperRealActiveGaussianDim q
  let B : (Fin n → ℝ) → ℝ := fun y =>
    longCodePaperRealGaussianBlock (q := q) c y
  have hleft_int :
      Integrable
        (fun y : Fin n → ℝ => 2 * a0 ^ (3 : ℕ) + (B y ^ (2 : ℕ)) * (6 * a0))
        (Gaussian.gaussianPi n) := by
    have hconst :
        Integrable (fun _ : Fin n → ℝ => 2 * a0 ^ (3 : ℕ)) (Gaussian.gaussianPi n) := by
      exact integrable_const (c := 2 * a0 ^ (3 : ℕ))
    have hsq :
        Integrable (fun y : Fin n → ℝ => (B y ^ (2 : ℕ)) * (6 * a0)) (Gaussian.gaussianPi n) := by
      refine ((integrable_sq_longCodePaperRealGaussianBlock (q := q) c).const_mul (6 * a0)).congr ?_
      filter_upwards with y
      ring
    exact hconst.add hsq
  have hplus_int :
      Integrable
        (fun y : Fin n → ℝ => |a0 + B y| ^ (3 : ℕ))
        (Gaussian.gaussianPi n) := by
    simpa [B] using
      integrable_abs_const_add_longCodePaperRealGaussianBlock_pow_three (q := q) a0 c
  have hminus_int :
      Integrable
        (fun y : Fin n → ℝ => |a0 - B y| ^ (3 : ℕ))
        (Gaussian.gaussianPi n) := by
    refine (integrable_abs_const_add_longCodePaperRealGaussianBlock_pow_three (q := q) a0
      (fun u => -c u)).congr ?_
    filter_upwards with y
    have hnegc :
        longCodePaperRealGaussianBlock (q := q) (fun u => -c u) y = -B y := by
      simp [B, longCodePaperRealGaussianBlock]
    rw [hnegc]
    simp [sub_eq_add_neg]
  have hright_int :
      Integrable
        (fun y : Fin n → ℝ => |a0 + B y| ^ (3 : ℕ) + |a0 - B y| ^ (3 : ℕ))
        (Gaussian.gaussianPi n) := by
    exact hplus_int.add hminus_int
  have hpoint :
      ∀ y : Fin n → ℝ,
        2 * a0 ^ (3 : ℕ) + (B y ^ (2 : ℕ)) * (6 * a0)
          ≤
        |a0 + B y| ^ (3 : ℕ) + |a0 - B y| ^ (3 : ℕ) := by
    intro y
    simpa [B, mul_comm, mul_left_comm, mul_assoc] using
      two_mul_pow_three_add_six_mul_mul_sq_le_abs_add_pow_three_add_abs_sub_pow_three
        (a := a0) (z := B y) ha0
  have hmono :
      Gaussian.gaussianMean n
          (fun y : Fin n → ℝ => 2 * a0 ^ (3 : ℕ) + (B y ^ (2 : ℕ)) * (6 * a0))
        ≤
      Gaussian.gaussianMean n
          (fun y : Fin n → ℝ => |a0 + B y| ^ (3 : ℕ) + |a0 - B y| ^ (3 : ℕ)) := by
    exact gaussianMean_mono_of_integrable n hleft_int hright_int hpoint
  have hsq :
      Gaussian.gaussianMean n (fun y : Fin n → ℝ => (B y) ^ (2 : ℕ))
        =
      ∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ) := by
    simpa [B, Gaussian.gaussianMean] using
      gaussianMean_sq_longCodePaperRealGaussianBlock (q := q) (c := c)
  have hleft :
      Gaussian.gaussianMean n
          (fun y : Fin n → ℝ => 2 * a0 ^ (3 : ℕ) + (B y ^ (2 : ℕ)) * (6 * a0))
        =
      2 * a0 ^ (3 : ℕ) + (∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ)) * (6 * a0) := by
    have hconst_mean :
        Gaussian.gaussianMean n (fun _ : Fin n → ℝ => 2 * a0 ^ (3 : ℕ)) = 2 * a0 ^ (3 : ℕ) := by
      unfold Gaussian.gaussianMean _root_.gaussianMean
      simp
    calc
      Gaussian.gaussianMean n
          (fun y : Fin n → ℝ => 2 * a0 ^ (3 : ℕ) + (B y ^ (2 : ℕ)) * (6 * a0))
        =
      Gaussian.gaussianMean n (fun _ : Fin n → ℝ => 2 * a0 ^ (3 : ℕ)) +
        Gaussian.gaussianMean n (fun y : Fin n → ℝ => (B y ^ (2 : ℕ)) * (6 * a0)) := by
            unfold Gaussian.gaussianMean _root_.gaussianMean
            simpa using
              (MeasureTheory.integral_add
                (integrable_const (c := 2 * a0 ^ (3 : ℕ)))
                (((integrable_sq_longCodePaperRealGaussianBlock (q := q) c).const_mul
                  (6 * a0)).congr (by
                    filter_upwards with y
                    ring)))
      _ =
      2 * a0 ^ (3 : ℕ) +
        Gaussian.gaussianMean n (fun y : Fin n → ℝ => (B y ^ (2 : ℕ))) * (6 * a0) := by
            rw [hconst_mean, gaussianMean_mul_const]
      _ = 2 * a0 ^ (3 : ℕ) + (∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ)) * (6 * a0) := by
            rw [hsq]
  have hright :
      Gaussian.gaussianMean n
          (fun y : Fin n → ℝ => |a0 + B y| ^ (3 : ℕ) + |a0 - B y| ^ (3 : ℕ))
        =
      2 * Gaussian.gaussianMean n (fun y : Fin n → ℝ => |a0 + B y| ^ (3 : ℕ)) := by
    calc
      Gaussian.gaussianMean n
          (fun y : Fin n → ℝ => |a0 + B y| ^ (3 : ℕ) + |a0 - B y| ^ (3 : ℕ))
        =
      Gaussian.gaussianMean n (fun y : Fin n → ℝ => |a0 + B y| ^ (3 : ℕ)) +
        Gaussian.gaussianMean n (fun y : Fin n → ℝ => |a0 - B y| ^ (3 : ℕ)) := by
            unfold Gaussian.gaussianMean _root_.gaussianMean
            simpa using MeasureTheory.integral_add hplus_int hminus_int
      _ =
      Gaussian.gaussianMean n (fun y : Fin n → ℝ => |a0 + B y| ^ (3 : ℕ)) +
        Gaussian.gaussianMean n (fun y : Fin n → ℝ => |a0 + B y| ^ (3 : ℕ)) := by
            rw [gaussianMean_abs_const_sub_longCodePaperRealGaussianBlock_pow_three_eq
              (q := q) a0 c]
      _ = 2 * Gaussian.gaussianMean n (fun y : Fin n → ℝ => |a0 + B y| ^ (3 : ℕ)) := by
            ring
  have hmain :
      2 * a0 ^ (3 : ℕ) + (∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ)) * (6 * a0)
        ≤
      2 * Gaussian.gaussianMean n (fun y : Fin n → ℝ => |a0 + B y| ^ (3 : ℕ)) := by
    rw [← hleft, ← hright]
    exact hmono
  nlinarith

theorem gaussianMean_abs_const_add_longCodePaperRealGaussianBlock_pow_three_ge_abs_cube_add_three_mul_sq
    {q : ℕ} [NeZero q]
    (a0 : ℝ)
    (c : LongCodePaperRealCoord q → ℝ) :
    |a0| ^ (3 : ℕ) + 3 * |a0| * (∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ))
      ≤
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun y => |a0 + longCodePaperRealGaussianBlock (q := q) c y| ^ (3 : ℕ)) := by
  by_cases ha0 : 0 ≤ a0
  · simpa [abs_of_nonneg ha0] using
      gaussianMean_abs_const_add_longCodePaperRealGaussianBlock_pow_three_ge_nonneg_base_cube_add_three_mul_sq
        (q := q) a0 ha0 c
  · have hneg0 : 0 ≤ -a0 := by linarith
    have habs : |a0| = -a0 := by
      exact abs_of_neg (lt_of_not_ge ha0)
    calc
      |a0| ^ (3 : ℕ) + 3 * |a0| * (∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ))
        =
      (-a0) ^ (3 : ℕ) + 3 * (-a0) * (∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ)) := by
          rw [habs]
      _ ≤
      Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun y => |-a0 + longCodePaperRealGaussianBlock (q := q) c y| ^ (3 : ℕ)) := by
          exact
            gaussianMean_abs_const_add_longCodePaperRealGaussianBlock_pow_three_ge_nonneg_base_cube_add_three_mul_sq
              (q := q) (-a0) hneg0 c
      _ =
      Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun y => |a0 + longCodePaperRealGaussianBlock (q := q) c y| ^ (3 : ℕ)) := by
          rw [← gaussianMean_abs_const_add_longCodePaperRealGaussianBlock_pow_three_eq_neg_const
            (q := q) a0 c]

theorem
    gaussianMean_abs_longCodePaperRealChainBase_add_gaussianBlock_pow_three_sub_abs_base_cube_ge
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    3 *
        |longCodePaperRealChainBase (q := q) (R := R) γ d k h x y| *
        (∑ u : LongCodePaperRealCoord q,
          (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y u) ^ (2 : ℕ))
      ≤
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun yk =>
          |longCodePaperRealChainBase (q := q) (R := R) γ d k h x y +
              longCodePaperRealGaussianBlock (q := q)
                (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y) yk| ^ (3 : ℕ)) -
      |longCodePaperRealChainBase (q := q) (R := R) γ d k h x y| ^ (3 : ℕ) := by
  have h :=
    gaussianMean_abs_const_add_longCodePaperRealGaussianBlock_pow_three_ge_abs_cube_add_three_mul_sq
      (q := q)
      (longCodePaperRealChainBase (q := q) (R := R) γ d k h x y)
      (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y)
  linarith

end

end UniqueGames.ConstantRegime
