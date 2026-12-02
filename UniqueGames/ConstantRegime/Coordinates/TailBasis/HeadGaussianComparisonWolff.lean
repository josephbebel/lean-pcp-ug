import ForMathlib.Analysis.Complex.ConjAbsCompat
import UniqueGames.LongCodeMOO.Gaussian.FiniteHermiteConcrete
import UniqueGames.ConstantRegime.Coordinates.Direct.AveragedCoeffCubicReduction
import UniqueGames.ConstantRegime.Coordinates.GaussianTailReduction
import UniqueGames.ConstantRegime.Coordinates.TailBasis.HeadFiniteHermiteReduction
import UniqueGames.ConstantRegime.Coordinates.TailBasis.TailOneSidedWolff

/-!
# UniqueGames.ConstantRegime.Coordinates.TailBasis.HeadGaussianComparisonWolff

Head-Gaussian comparison for paper-coordinate cubic replacement.

The refuted grouped comparison theorem kept the head-support factor `η ^ |S|` inside the grouped
`L²` quantity. The comparison here places that factor on the Gaussian side and provides:

* the noisy paper-coordinate tail-basis sum is rewritten as a tail-Gaussian grouped sum;
* that grouped sum is shown to have integrable cube moment on the tail Gaussian slice;
* the real and imaginary parts satisfy the expected finite-Hermite `L² → L³` comparison.

`UniqueGames.ConstantRegime.Coordinates.TailBasis.HeadGaussianComparisonPackaging` uses these
fixed-`x` bounds to obtain the product-space comparison.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators

noncomputable section

def longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q (R + 1))
    (y : Fin (longCodePaperGaussianDim q R) → ℝ) : ℂ :=
  Finset.sum
    ((longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d).image
      (fun β =>
        longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β))
    (fun S =>
      (((η ^ S.card : ℝ) : ℂ)) *
        longCodePaperCoordinateHeadSupportGaussianMonomial (q := q) (R := R) S y *
        longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
          (q := q) (R := R) η d k c S x)

lemma memLp_three_of_integrable_norm_three_headGaussian
    {α : Type*} [MeasurableSpace α]
    {E : Type*} [NormedAddCommGroup E]
    (μ : Measure α) (f : α → E)
    (hf : AEStronglyMeasurable f μ)
    (hint : Integrable (fun x : α => ‖f x‖ ^ (3 : ℝ)) μ) :
    MeasureTheory.MemLp f (ENNReal.ofReal (3 : ℝ)) μ := by
  have hp_ne_zero : ENNReal.ofReal (3 : ℝ) ≠ 0 := by
    exact ENNReal.ofReal_ne_zero_iff.2 (by positivity : 0 < (3 : ℝ))
  have hp_ne_top : ENNReal.ofReal (3 : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal (3 : ℝ)).toReal = (3 : ℝ) := by
    exact ENNReal.toReal_ofReal (by positivity : 0 ≤ (3 : ℝ))
  have hint' :
      Integrable (fun x : α => ‖f x‖ ^ (ENNReal.ofReal (3 : ℝ)).toReal) μ := by
    rw [hp_toReal]
    exact hint
  exact
    (MeasureTheory.integrable_norm_rpow_iff
      (f := f) (μ := μ) hf hp_ne_zero hp_ne_top).1 hint'

lemma complex_re_sq_le_normSq (z : ℂ) :
    (Complex.re z) ^ (2 : ℕ) ≤ Complex.normSq z := by
  have him_nonneg : 0 ≤ (Complex.im z) ^ (2 : ℕ) := by positivity
  have hnorm : Complex.normSq z = (Complex.re z) ^ (2 : ℕ) + (Complex.im z) ^ (2 : ℕ) := by
    simp [Complex.normSq, pow_two]
  rw [hnorm]
  linarith

lemma complex_im_sq_le_normSq (z : ℂ) :
    (Complex.im z) ^ (2 : ℕ) ≤ Complex.normSq z := by
  have hre_nonneg : 0 ≤ (Complex.re z) ^ (2 : ℕ) := by positivity
  have hnorm : Complex.normSq z = (Complex.re z) ^ (2 : ℕ) + (Complex.im z) ^ (2 : ℕ) := by
    simp [Complex.normSq, pow_two]
  rw [hnorm]
  linarith

lemma complex_ofReal_pow_re (x : ℝ) (n : ℕ) :
    (((x : ℂ) ^ n).re) = x ^ n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      simp [pow_succ, Complex.mul_re, ih, mul_comm]

lemma complex_ofReal_pow_im (x : ℝ) (n : ℕ) :
    (((x : ℂ) ^ n).im) = 0 := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      simp [pow_succ, Complex.mul_im, ih, mul_comm]

lemma complex_ofReal_mul_ofReal_mul_re
    (a b : ℝ) (z : ℂ) :
    ((((a : ℂ) * ((b : ℂ)) * z)).re) = a * b * Complex.re z := by
  simp [Complex.mul_re, Complex.mul_im, mul_comm, mul_left_comm]

lemma complex_ofReal_mul_ofReal_mul_im
    (a b : ℝ) (z : ℂ) :
    ((((a : ℂ) * ((b : ℂ)) * z)).im) = a * b * Complex.im z := by
  simp [Complex.mul_re, Complex.mul_im, mul_comm, mul_left_comm]

lemma complex_im_sum
    {α : Type*}
    (s : Finset α)
    (f : α → ℂ) :
    Complex.im (Finset.sum s f) = Finset.sum s (fun a => Complex.im (f a)) := by
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a t ha ht
    simp [ha, ht, Complex.add_im]

lemma two_sqrt_two_le_three : 2 * Real.sqrt 2 ≤ (3 : ℝ) := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by positivity)]

lemma two_sqrt_two_le_sqrt_q_add_two
    (q : ℕ) [NeZero q] :
    2 * Real.sqrt 2 ≤ Real.sqrt q + 2 := by
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_neZero q)
  have hsqrt_q : (1 : ℝ) ≤ Real.sqrt q := by
    exact (Real.one_le_sqrt).2 hq1
  linarith [two_sqrt_two_le_three]

lemma measurable_longCodePaperCoordinateHeadSupportGaussianMonomial
    {q R : ℕ} [NeZero q]
    (S : Finset (longCodePaperGaussianIndex q R)) :
    Measurable (longCodePaperCoordinateHeadSupportGaussianMonomial (q := q) (R := R) S) := by
  have hEq :
      longCodePaperCoordinateHeadSupportGaussianMonomial (q := q) (R := R) S
        =
      fun y : Fin (longCodePaperGaussianDim q R) → ℝ =>
        ((hermiteNormalizedMulti
            (n := longCodePaperGaussianDim q R)
            (setIndex (n := longCodePaperGaussianDim q R)
              (S.image (longCodePaperGaussianEquiv q R)))
            y : ℝ) : ℂ) := by
    funext y
    simpa using
      longCodePaperCoordinateHeadSupportGaussianMonomial_eq_hermiteNormalizedMulti_setIndex
        (q := q) (R := R) S y
  rw [hEq]
  exact
    Complex.measurable_ofReal.comp
      (measurable_hermiteNormalizedMulti
        (n := longCodePaperGaussianDim q R)
        (setIndex (n := longCodePaperGaussianDim q R)
          (S.image (longCodePaperGaussianEquiv q R))))

lemma longCodePaperCoordinateTailBasisSumC_noisyCoeff_eq_headGaussianTailNoisySumC_comp_tail
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q (R + 1))
    (z : Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) :
    longCodePaperCoordinateTailBasisSumC
        (q := q) (R := R) d k
        (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
        x z
      =
    longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
      (q := q) (R := R) η d k c x
      (longCodePaperGaussianTail (q := q) (R := R) k z) := by
  simpa [longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC] using
    longCodePaperCoordinateTailBasisSumC_noisyCoeff_eq_sum_headSupportGaussianMonomial_mul_tailNoisyBlocks
      (q := q) (R := R) η d k c x z

lemma measurable_longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q (R + 1)) :
    Measurable
      (longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
        (q := q) (R := R) η d k c x) := by
  unfold longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
  refine Finset.measurable_sum _ ?_
  intro S hS
  simpa [mul_assoc] using
    (measurable_const.mul
      (measurable_longCodePaperCoordinateHeadSupportGaussianMonomial
        (q := q) (R := R) S)).mul_const
      (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
        (q := q) (R := R) η d k c S x)

lemma integrable_cube_headSupportGaussianMonomial_abs
    {q R : ℕ} [NeZero q]
    (S : Finset (longCodePaperGaussianIndex q R)) :
    Integrable
      (fun y : Fin (longCodePaperGaussianDim q R) → ℝ =>
        (Finset.prod (S.image (longCodePaperGaussianEquiv q R)) (fun i => |y i|)) ^ (3 : ℕ))
      (Gaussian.gaussianPi (longCodePaperGaussianDim q R)) := by
  let T : Finset (Fin (longCodePaperGaussianDim q R)) :=
    S.image (longCodePaperGaussianEquiv q R)
  have hprod :
      (fun y : Fin (longCodePaperGaussianDim q R) → ℝ =>
        (Finset.prod T (fun i => |y i|)) ^ (3 : ℕ))
        =
      fun y : Fin (longCodePaperGaussianDim q R) → ℝ =>
        Finset.prod Finset.univ (fun i : Fin (longCodePaperGaussianDim q R) =>
          if i ∈ T then |y i| ^ (3 : ℕ) else 1) := by
    funext y
    have hpow_prod :
        ∀ t : Finset (Fin (longCodePaperGaussianDim q R)),
          Finset.prod t (fun i => |y i| ^ (3 : ℕ))
            =
          (Finset.prod t (fun i => |y i|)) ^ (3 : ℕ) := by
        intro t
        refine Finset.induction_on t ?_ ?_
        · simp
        · intro a s ha hs
          simp [ha, hs, mul_pow]
    calc
      (Finset.prod T (fun i => |y i|)) ^ (3 : ℕ)
        = Finset.prod T (fun i => |y i| ^ (3 : ℕ)) := by
            symm
            exact hpow_prod T
      _ =
          Finset.prod T (fun i : Fin (longCodePaperGaussianDim q R) =>
            if i ∈ T then |y i| ^ (3 : ℕ) else 1) := by
            refine Finset.prod_congr rfl ?_
            intro i hi
            simp [hi]
          _ = Finset.prod Finset.univ (fun i : Fin (longCodePaperGaussianDim q R) =>
                if i ∈ T then |y i| ^ (3 : ℕ) else 1) := by
                symm
                simp
  rw [hprod]
  refine (MeasureTheory.Integrable.fintype_prod
    (ι := Fin (longCodePaperGaussianDim q R))
    (E := ℝ)
    (𝕜 := ℝ)
    (μ := fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)
    (f := fun i t => if i ∈ T then |t| ^ (3 : ℕ) else 1) ?_).congr ?_
  · intro i
    by_cases hi : i ∈ T
    · simpa [hi] using
        (integrable_abs_rpow_gaussianReal (m := (3 : ℝ)) (by positivity))
    · simp [hi]
  · filter_upwards with y
    simp

-- This integrability proof uses a local heartbeat budget because product-support majorization
-- times out at the default limit. The expensive step is the absolute-value/product bound;
-- extracting it is the prerequisite for reassessing the default-budget proof.
set_option maxHeartbeats 2000000 in
lemma integrable_absCube_longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q (R + 1)) :
    Integrable
      (fun y : Fin (longCodePaperGaussianDim q R) → ℝ =>
        ‖longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
            (q := q) (R := R) η d k c x y‖ ^ (3 : ℕ))
      (Gaussian.gaussianPi (longCodePaperGaussianDim q R)) := by
  let s : Finset (Finset (longCodePaperGaussianIndex q R)) :=
    (longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d).image
      (fun β => longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β)
  let termAbs :
      Finset (longCodePaperGaussianIndex q R) →
        (Fin (longCodePaperGaussianDim q R) → ℝ) → ℝ :=
    fun S y =>
      ‖(((η ^ S.card : ℝ) : ℂ) *
          longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
            (q := q) (R := R) η d k c S x)‖ *
        Finset.prod (S.image (longCodePaperGaussianEquiv q R)) (fun i => |y i|)
  let major : (Fin (longCodePaperGaussianDim q R) → ℝ) → ℝ :=
    fun y => Finset.sum s fun S => termAbs S y
  have hmajor_nonneg : ∀ y, 0 ≤ major y := by
    intro y
    unfold major termAbs
    exact Finset.sum_nonneg fun S hS => by positivity
  have hpoint :
      ∀ y : Fin (longCodePaperGaussianDim q R) → ℝ,
        ‖longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
            (q := q) (R := R) η d k c x y‖ ^ (3 : ℕ)
          ≤
        major y ^ (3 : ℕ) := by
    intro y
    have hsum :
        ‖longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
            (q := q) (R := R) η d k c x y‖
          ≤
        major y := by
      unfold longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC major termAbs
      calc
        ‖Finset.sum s (fun S =>
            (((η ^ S.card : ℝ) : ℂ)) *
              longCodePaperCoordinateHeadSupportGaussianMonomial (q := q) (R := R) S y *
              longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
                (q := q) (R := R) η d k c S x)‖
          ≤
        Finset.sum s (fun S =>
          ‖(((η ^ S.card : ℝ) : ℂ)) *
              longCodePaperCoordinateHeadSupportGaussianMonomial (q := q) (R := R) S y *
              longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
                (q := q) (R := R) η d k c S x‖) := by
            exact norm_sum_le _ _
        _ =
        Finset.sum s (fun S => termAbs S y) := by
            refine Finset.sum_congr rfl ?_
            intro S hS
            unfold termAbs
            rw [norm_mul, norm_mul]
            unfold longCodePaperCoordinateHeadSupportGaussianMonomial
            simp [mul_assoc, mul_comm]
    exact pow_le_pow_left₀ (norm_nonneg _) hsum 3
  have hmajor_pow :
      ∀ y : Fin (longCodePaperGaussianDim q R) → ℝ,
        major y ^ (3 : ℕ)
          ≤
        (s.card : ℝ) ^ (2 : ℕ) * Finset.sum s (fun S => (termAbs S y) ^ (3 : ℕ)) := by
    intro y
    have hterm_nonneg : ∀ S : Finset (longCodePaperGaussianIndex q R), 0 ≤ termAbs S y := by
      intro S
      unfold termAbs
      positivity
    have hpow :=
      (pow_sum_le_card_mul_sum_pow
        (s := s)
        (f := fun S => termAbs S y)
        (hf := by
          intro S hS
          simpa using hterm_nonneg S)
        2)
    simpa [major, pow_succ, pow_two, mul_assoc, mul_left_comm, mul_comm] using hpow
  have hterm_int :
      ∀ S : Finset (longCodePaperGaussianIndex q R),
        Integrable (fun y : Fin (longCodePaperGaussianDim q R) → ℝ => (termAbs S y) ^ (3 : ℕ))
          (Gaussian.gaussianPi (longCodePaperGaussianDim q R)) := by
    intro S
    have hcube :
        Integrable
          (fun y : Fin (longCodePaperGaussianDim q R) → ℝ =>
            (Finset.prod (S.image (longCodePaperGaussianEquiv q R)) (fun i => |y i|)) ^ (3 : ℕ))
          (Gaussian.gaussianPi (longCodePaperGaussianDim q R)) :=
      integrable_cube_headSupportGaussianMonomial_abs (q := q) (R := R) S
    have hEq :
        (fun y : Fin (longCodePaperGaussianDim q R) → ℝ => (termAbs S y) ^ (3 : ℕ))
          =
        fun y : Fin (longCodePaperGaussianDim q R) → ℝ =>
          ‖(((η ^ S.card : ℝ) : ℂ) *
              longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
                (q := q) (R := R) η d k c S x)‖ ^ (3 : ℕ) *
            (Finset.prod (S.image (longCodePaperGaussianEquiv q R)) (fun i => |y i|)) ^ (3 : ℕ) := by
      funext y
      unfold termAbs
      ring_nf
    rw [hEq]
    exact hcube.const_mul _
  have hmajor_meas :
      Measurable major := by
    unfold major
    refine Finset.measurable_sum _ ?_
    intro S hS
    have hprod_meas :
        Measurable
          (fun y : Fin (longCodePaperGaussianDim q R) → ℝ =>
            Finset.prod (S.image (longCodePaperGaussianEquiv q R)) (fun i => |y i|)) := by
      refine Finset.measurable_prod _ ?_
      intro i hi
      exact (measurable_pi_apply i).abs
    have hterm_meas :
        Measurable (fun y : Fin (longCodePaperGaussianDim q R) → ℝ => termAbs S y) := by
      simpa [termAbs] using
        hprod_meas.const_mul
          ‖(((η ^ S.card : ℝ) : ℂ) *
            longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
              (q := q) (R := R) η d k c S x)‖
    exact hterm_meas
  have hmajor_int :
      Integrable (fun y : Fin (longCodePaperGaussianDim q R) → ℝ => major y ^ (3 : ℕ))
        (Gaussian.gaussianPi (longCodePaperGaussianDim q R)) := by
    have hsum_int :
        Integrable
          (fun y : Fin (longCodePaperGaussianDim q R) → ℝ =>
            Finset.sum s (fun S => (termAbs S y) ^ (3 : ℕ)))
          (Gaussian.gaussianPi (longCodePaperGaussianDim q R)) := by
      refine Finset.induction_on s ?_ ?_
      · simp
      · intro a t ha ht
        have hsum_eq :
            (fun y : Fin (longCodePaperGaussianDim q R) → ℝ =>
              ∑ S ∈ insert a t, termAbs S y ^ (3 : ℕ))
              =
            ((fun y : Fin (longCodePaperGaussianDim q R) → ℝ =>
                termAbs a y ^ (3 : ℕ)) +
              fun y => ∑ S ∈ t, termAbs S y ^ (3 : ℕ)) := by
          funext y
          simp [Finset.sum_insert, ha]
        rw [hsum_eq]
        exact (hterm_int a).add ht
    refine (hsum_int.const_mul ((s.card : ℝ) ^ (2 : ℕ))).mono' ?_ ?_
    · exact
        (hmajor_meas.pow_const 3).aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hmajor_nonneg y) _)]
      exact hmajor_pow y
  refine hmajor_int.mono' ?_ ?_
  · exact
      ((measurable_longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
        (q := q) (R := R) η d k c x).norm.pow_const 3).aestronglyMeasurable
  · filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact hpoint y

lemma headSupport_setIndex_injOn
    {q R : ℕ} [NeZero q]
    (s : Finset (Finset (longCodePaperGaussianIndex q R))) :
    Set.InjOn
      (fun S : Finset (longCodePaperGaussianIndex q R) =>
        setIndex (n := longCodePaperGaussianDim q R)
          (S.image (longCodePaperGaussianEquiv q R)))
      (↑s : Set (Finset (longCodePaperGaussianIndex q R))) := by
  intro S hS T hT hST
  ext x
  have hx :=
      congrArg
        (fun f =>
          f (longCodePaperGaussianEquiv q R x))
        hST
  by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;>
    simp [setIndex, hxS, hxT] at hx ⊢

lemma gaussianMean_abs_re_headGaussianTailNoisySum_le_blockMass
    {q R : ℕ} [NeZero q]
    {η : ℝ}
    (hη0 : 0 ≤ η)
    (hηle : η ≤ 1 / Real.sqrt 2)
    (d : ℕ)
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q (R + 1)) :
    Gaussian.gaussianMean (longCodePaperGaussianDim q R)
      (fun y =>
        |Complex.re
            (longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
              (q := q) (R := R) η d k c x y)| ^ (3 : ℕ))
      ≤
    (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
      (q := q) (R := R) η d k c x) ^ (3 / 2 : ℝ) := by
  let s : Finset (Finset (longCodePaperGaussianIndex q R)) :=
    (longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d).image
      (fun β => longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β)
  let α :
      Finset (longCodePaperGaussianIndex q R) →
        Fin (longCodePaperGaussianDim q R) → ℕ :=
    fun S =>
      setIndex (n := longCodePaperGaussianDim q R)
        (S.image (longCodePaperGaussianEquiv q R))
  let coeffRe : Finset (longCodePaperGaussianIndex q R) → ℝ :=
    fun S =>
      (Real.sqrt 2 * η) ^ S.card *
        Complex.re
          (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
            (q := q) (R := R) η d k c S x)
  have hsqrt2η_nonneg : 0 ≤ Real.sqrt 2 * η := by positivity
  have hsqrt2η_sq_le_one : (Real.sqrt 2 * η) ^ (2 : ℕ) ≤ 1 := by
    have hsqrt2_nonneg : 0 ≤ Real.sqrt 2 := by positivity
    have hsqrt2_pos : 0 < Real.sqrt 2 := by positivity
    have hscale_le : Real.sqrt 2 * η ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left hηle hsqrt2_nonneg
      have hright : Real.sqrt 2 * (1 / Real.sqrt 2 : ℝ) = 1 := by
        field_simp [hsqrt2_pos.ne']
      simpa [hright] using hm
    nlinarith
  have hleft_repr :
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun y =>
          |Complex.re
              (longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
                (q := q) (R := R) η d k c x y)| ^ (3 : ℕ))
        =
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun y =>
          |gaussianNoiseOp (longCodePaperGaussianDim q R) (1 / Real.sqrt 2)
              (mooFiniteHermiteSum (n := longCodePaperGaussianDim q R) s α coeffRe) y| ^ (3 : ℕ)) := by
    congr 1
    funext y
    rw [← noiseOp_eq_gaussianNoiseOp (n := longCodePaperGaussianDim q R)
      (ρ := (1 / Real.sqrt 2 : ℝ))
      (f := mooFiniteHermiteSum (n := longCodePaperGaussianDim q R) s α coeffRe)]
    rw [noiseOp_mooFiniteHermiteSum
      (n := longCodePaperGaussianDim q R)
      (ι := Finset (longCodePaperGaussianIndex q R))
      (ρ := (1 / Real.sqrt 2 : ℝ))
      ⟨by positivity, by
        have hsqrt2_ge_one : (1 : ℝ) ≤ Real.sqrt 2 := by
          exact (Real.one_le_sqrt).2 (by norm_num)
        have hsqrt2_pos : 0 < Real.sqrt 2 := by positivity
        have hsqrt2_ne : (Real.sqrt 2 : ℝ) ≠ 0 := ne_of_gt hsqrt2_pos
        field_simp [hsqrt2_ne]
        exact hsqrt2_ge_one⟩
      s α coeffRe y]
    have hsum :
        mooFiniteHermiteSum
            (n := longCodePaperGaussianDim q R)
            s α
            (fun j =>
              ((1 / Real.sqrt 2 : ℝ) ^
                  multiDegree (n := longCodePaperGaussianDim q R) (α j)) *
                coeffRe j)
            y
          =
        Complex.re
          (longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
            (q := q) (R := R) η d k c x y) := by
      unfold mooFiniteHermiteSum longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC coeffRe α
      rw [Complex.map_sum]
      refine Finset.sum_congr rfl ?_
      intro S hS
      have hdeg :
          multiDegree
              (n := longCodePaperGaussianDim q R)
              (setIndex (n := longCodePaperGaussianDim q R)
                (S.image (longCodePaperGaussianEquiv q R)))
            =
          S.card :=
        multiDegree_setIndex_headSupportImage_eq_card (q := q) (R := R) S
      have hscale :
          (1 / Real.sqrt 2 : ℝ) ^ S.card * (Real.sqrt 2 * η) ^ S.card = η ^ S.card := by
        rw [mul_pow]
        have hsqrt2_pos : 0 < Real.sqrt 2 := by positivity
        have hsqrt2_ne : (Real.sqrt 2 : ℝ) ≠ 0 := ne_of_gt hsqrt2_pos
        have hone :
            (1 / Real.sqrt 2 : ℝ) * (Real.sqrt 2 * η) = η := by
          field_simp [hsqrt2_ne]
        simp
      simp only [hdeg]
      calc
        (1 / Real.sqrt 2 : ℝ) ^ S.card *
              ((Real.sqrt 2 * η) ^ S.card *
                  Complex.re
                    (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
                      (q := q) (R := R) η d k c S x)) *
            hermiteNormalizedMulti
              (n := longCodePaperGaussianDim q R)
              (setIndex (n := longCodePaperGaussianDim q R)
                (S.image (longCodePaperGaussianEquiv q R)))
              y
            =
          ((1 / Real.sqrt 2 : ℝ) ^ S.card * (Real.sqrt 2 * η) ^ S.card) *
              (Complex.re
                (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
                  (q := q) (R := R) η d k c S x) *
                hermiteNormalizedMulti
                  (n := longCodePaperGaussianDim q R)
                  (setIndex (n := longCodePaperGaussianDim q R)
                    (S.image (longCodePaperGaussianEquiv q R)))
                  y) := by
              ring
        _ =
          (η ^ S.card) *
              (Complex.re
                (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
                  (q := q) (R := R) η d k c S x) *
                hermiteNormalizedMulti
                  (n := longCodePaperGaussianDim q R)
                  (setIndex (n := longCodePaperGaussianDim q R)
                    (S.image (longCodePaperGaussianEquiv q R)))
                  y) := by
              rw [hscale]
        _ =
          (η ^ S.card) *
            hermiteNormalizedMulti
              (n := longCodePaperGaussianDim q R)
              (setIndex (n := longCodePaperGaussianDim q R)
                (S.image (longCodePaperGaussianEquiv q R)))
              y *
            Complex.re
              (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
                (q := q) (R := R) η d k c S x) := by
              ring
        _ = (↑(η ^ S.card) *
              (((hermiteNormalizedMulti
                  (n := longCodePaperGaussianDim q R)
                  (setIndex (n := longCodePaperGaussianDim q R)
                    (S.image (longCodePaperGaussianEquiv q R)))
                  y : ℝ) : ℂ)) *
              longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
                (q := q) (R := R) η d k c S x).re := by
              have hpow_re : (((η : ℂ) ^ S.card).re) = η ^ S.card :=
                complex_ofReal_pow_re η S.card
              have hpow_im : (((η : ℂ) ^ S.card).im) = 0 :=
                complex_ofReal_pow_im η S.card
              symm
              rw [Complex.mul_re, Complex.mul_im, Complex.mul_re]
              simp [hpow_re, hpow_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
                mul_comm]
        _ = (↑(η ^ S.card) *
              longCodePaperCoordinateHeadSupportGaussianMonomial (q := q) (R := R) S y *
              longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
                (q := q) (R := R) η d k c S x).re := by
              simp [longCodePaperCoordinateHeadSupportGaussianMonomial_eq_hermiteNormalizedMulti_setIndex]
    rw [hsum]
  have hmain :=
    mooGaussianOUHypercontractiveSqrtTwo_mooFiniteHermiteSum
      (n := longCodePaperGaussianDim q R) (s := s) α coeffRe
  rw [← hleft_repr] at hmain
  have hinj : Set.InjOn α (↑s : Set _) :=
    headSupport_setIndex_injOn (q := q) (R := R) s
  have hsq :
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun y =>
          (mooFiniteHermiteSum (n := longCodePaperGaussianDim q R) s α coeffRe y) ^ (2 : ℕ))
        =
      Finset.sum s (fun S => (coeffRe S) ^ (2 : ℕ)) := by
    rw [gaussianMean_sq_mooFiniteHermiteSum
      (n := longCodePaperGaussianDim q R) s α coeffRe hinj]
  rw [hsq] at hmain
  have hcoeff_le :
      Finset.sum s (fun S => (coeffRe S) ^ (2 : ℕ))
        ≤
      longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
        (q := q) (R := R) η d k c x := by
    unfold coeffRe longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
    refine Finset.sum_le_sum ?_
    intro S hS
    have hpow_le_one :
        (Real.sqrt 2 * η) ^ (2 * S.card : ℕ) ≤ 1 := by
      have hpow_le_one' :
          ((Real.sqrt 2 * η) ^ (2 : ℕ)) ^ S.card ≤ 1 := by
        exact pow_le_one₀ (n := S.card) (by positivity) hsqrt2η_sq_le_one
      simpa [pow_mul] using hpow_le_one'
    have hre_le :
        (Complex.re
            (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
              (q := q) (R := R) η d k c S x)) ^ (2 : ℕ)
          ≤
        Complex.normSq
          (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
            (q := q) (R := R) η d k c S x) :=
      complex_re_sq_le_normSq _
    calc
      ((Real.sqrt 2 * η) ^ S.card *
          Complex.re
            (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
              (q := q) (R := R) η d k c S x)) ^ (2 : ℕ)
          =
      (Real.sqrt 2 * η) ^ (2 * S.card : ℕ) *
        (Complex.re
          (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
            (q := q) (R := R) η d k c S x)) ^ (2 : ℕ) := by
            rw [mul_pow]
            ring
      _ ≤ 1 *
        Complex.normSq
          (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
            (q := q) (R := R) η d k c S x) := by
            exact mul_le_mul hpow_le_one hre_le (by positivity) (by positivity)
      _ = Complex.normSq
          (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
            (q := q) (R := R) η d k c S x) := by ring
  exact
    hmain.trans (Real.rpow_le_rpow
      (Finset.sum_nonneg fun S hS => by positivity)
      hcoeff_le
      (by positivity))

lemma gaussianMean_abs_im_headGaussianTailNoisySum_le_blockMass
    {q R : ℕ} [NeZero q]
    {η : ℝ}
    (hη0 : 0 ≤ η)
    (hηle : η ≤ 1 / Real.sqrt 2)
    (d : ℕ)
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q (R + 1)) :
    Gaussian.gaussianMean (longCodePaperGaussianDim q R)
      (fun y =>
        |Complex.im
            (longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
              (q := q) (R := R) η d k c x y)| ^ (3 : ℕ))
      ≤
    (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
      (q := q) (R := R) η d k c x) ^ (3 / 2 : ℝ) := by
  let s : Finset (Finset (longCodePaperGaussianIndex q R)) :=
    (longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d).image
      (fun β => longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β)
  let α :
      Finset (longCodePaperGaussianIndex q R) →
        Fin (longCodePaperGaussianDim q R) → ℕ :=
    fun S =>
      setIndex (n := longCodePaperGaussianDim q R)
        (S.image (longCodePaperGaussianEquiv q R))
  let coeffIm : Finset (longCodePaperGaussianIndex q R) → ℝ :=
    fun S =>
      (Real.sqrt 2 * η) ^ S.card *
        Complex.im
          (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
            (q := q) (R := R) η d k c S x)
  have hsqrt2η_nonneg : 0 ≤ Real.sqrt 2 * η := by positivity
  have hsqrt2η_sq_le_one : (Real.sqrt 2 * η) ^ (2 : ℕ) ≤ 1 := by
    have hsqrt2_nonneg : 0 ≤ Real.sqrt 2 := by positivity
    have hsqrt2_pos : 0 < Real.sqrt 2 := by positivity
    have hscale_le : Real.sqrt 2 * η ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left hηle hsqrt2_nonneg
      have hright : Real.sqrt 2 * (1 / Real.sqrt 2 : ℝ) = 1 := by
        field_simp [hsqrt2_pos.ne']
      simpa [hright] using hm
    nlinarith
  have hleft_repr :
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun y =>
          |Complex.im
              (longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
                (q := q) (R := R) η d k c x y)| ^ (3 : ℕ))
        =
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun y =>
          |gaussianNoiseOp (longCodePaperGaussianDim q R) (1 / Real.sqrt 2)
              (mooFiniteHermiteSum (n := longCodePaperGaussianDim q R) s α coeffIm) y| ^ (3 : ℕ)) := by
    congr 1
    funext y
    rw [← noiseOp_eq_gaussianNoiseOp (n := longCodePaperGaussianDim q R)
      (ρ := (1 / Real.sqrt 2 : ℝ))
      (f := mooFiniteHermiteSum (n := longCodePaperGaussianDim q R) s α coeffIm)]
    rw [noiseOp_mooFiniteHermiteSum
      (n := longCodePaperGaussianDim q R)
      (ι := Finset (longCodePaperGaussianIndex q R))
      (ρ := (1 / Real.sqrt 2 : ℝ))
      ⟨by positivity, by
        have hsqrt2_ge_one : (1 : ℝ) ≤ Real.sqrt 2 := by
          exact (Real.one_le_sqrt).2 (by norm_num)
        have hsqrt2_pos : 0 < Real.sqrt 2 := by positivity
        have hsqrt2_ne : (Real.sqrt 2 : ℝ) ≠ 0 := ne_of_gt hsqrt2_pos
        field_simp [hsqrt2_ne]
        exact hsqrt2_ge_one⟩
      s α coeffIm y]
    have hsum :
        mooFiniteHermiteSum
            (n := longCodePaperGaussianDim q R)
            s α
            (fun j =>
              ((1 / Real.sqrt 2 : ℝ) ^
                  multiDegree (n := longCodePaperGaussianDim q R) (α j)) *
                coeffIm j)
            y
          =
        Complex.im
          (longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
            (q := q) (R := R) η d k c x y) := by
      unfold mooFiniteHermiteSum longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC coeffIm α
      rw [complex_im_sum]
      refine Finset.sum_congr rfl ?_
      intro S hS
      have hdeg :
          multiDegree
              (n := longCodePaperGaussianDim q R)
              (setIndex (n := longCodePaperGaussianDim q R)
                (S.image (longCodePaperGaussianEquiv q R)))
            =
          S.card :=
        multiDegree_setIndex_headSupportImage_eq_card (q := q) (R := R) S
      have hscale :
          (1 / Real.sqrt 2 : ℝ) ^ S.card * (Real.sqrt 2 * η) ^ S.card = η ^ S.card := by
        rw [mul_pow]
        have hsqrt2_pos : 0 < Real.sqrt 2 := by positivity
        have hsqrt2_ne : (Real.sqrt 2 : ℝ) ≠ 0 := ne_of_gt hsqrt2_pos
        have hone :
            (1 / Real.sqrt 2 : ℝ) * (Real.sqrt 2 * η) = η := by
          field_simp [hsqrt2_ne]
        simp
      simp only [hdeg]
      calc
        (1 / Real.sqrt 2 : ℝ) ^ S.card *
              ((Real.sqrt 2 * η) ^ S.card *
                  Complex.im
                    (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
                      (q := q) (R := R) η d k c S x)) *
            hermiteNormalizedMulti
              (n := longCodePaperGaussianDim q R)
              (setIndex (n := longCodePaperGaussianDim q R)
                (S.image (longCodePaperGaussianEquiv q R)))
              y
            =
          ((1 / Real.sqrt 2 : ℝ) ^ S.card * (Real.sqrt 2 * η) ^ S.card) *
              (Complex.im
                (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
                  (q := q) (R := R) η d k c S x) *
                hermiteNormalizedMulti
                  (n := longCodePaperGaussianDim q R)
                  (setIndex (n := longCodePaperGaussianDim q R)
                    (S.image (longCodePaperGaussianEquiv q R)))
                  y) := by
              ring
        _ =
          (η ^ S.card) *
              (Complex.im
                (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
                  (q := q) (R := R) η d k c S x) *
                hermiteNormalizedMulti
                  (n := longCodePaperGaussianDim q R)
                  (setIndex (n := longCodePaperGaussianDim q R)
                    (S.image (longCodePaperGaussianEquiv q R)))
                  y) := by
              rw [hscale]
        _ =
          (η ^ S.card) *
            hermiteNormalizedMulti
              (n := longCodePaperGaussianDim q R)
              (setIndex (n := longCodePaperGaussianDim q R)
                (S.image (longCodePaperGaussianEquiv q R)))
              y *
            Complex.im
              (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
                (q := q) (R := R) η d k c S x) := by
              ring
        _ = (↑(η ^ S.card) *
              (((hermiteNormalizedMulti
                  (n := longCodePaperGaussianDim q R)
                  (setIndex (n := longCodePaperGaussianDim q R)
                    (S.image (longCodePaperGaussianEquiv q R)))
                  y : ℝ) : ℂ)) *
              longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
                (q := q) (R := R) η d k c S x).im := by
              simpa [mul_assoc, mul_comm, mul_left_comm] using
                (complex_ofReal_mul_ofReal_mul_im
                  (η ^ S.card)
                  (hermiteNormalizedMulti
                    (n := longCodePaperGaussianDim q R)
                    (setIndex (n := longCodePaperGaussianDim q R)
                      (S.image (longCodePaperGaussianEquiv q R)))
                    y)
                  (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
                    (q := q) (R := R) η d k c S x)).symm
        _ = (↑(η ^ S.card) *
              longCodePaperCoordinateHeadSupportGaussianMonomial (q := q) (R := R) S y *
              longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
                (q := q) (R := R) η d k c S x).im := by
              simp [longCodePaperCoordinateHeadSupportGaussianMonomial_eq_hermiteNormalizedMulti_setIndex]
    rw [hsum]
  have hmain :=
    mooGaussianOUHypercontractiveSqrtTwo_mooFiniteHermiteSum
      (n := longCodePaperGaussianDim q R) (s := s) α coeffIm
  rw [← hleft_repr] at hmain
  have hinj : Set.InjOn α (↑s : Set _) :=
    headSupport_setIndex_injOn (q := q) (R := R) s
  have hsq :
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun y =>
          (mooFiniteHermiteSum (n := longCodePaperGaussianDim q R) s α coeffIm y) ^ (2 : ℕ))
        =
      Finset.sum s (fun S => (coeffIm S) ^ (2 : ℕ)) := by
    rw [gaussianMean_sq_mooFiniteHermiteSum
      (n := longCodePaperGaussianDim q R) s α coeffIm hinj]
  rw [hsq] at hmain
  have hcoeff_le :
      Finset.sum s (fun S => (coeffIm S) ^ (2 : ℕ))
        ≤
      longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
        (q := q) (R := R) η d k c x := by
    unfold coeffIm longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
    refine Finset.sum_le_sum ?_
    intro S hS
    have hpow_le_one :
        (Real.sqrt 2 * η) ^ (2 * S.card : ℕ) ≤ 1 := by
      have hpow_le_one' :
          ((Real.sqrt 2 * η) ^ (2 : ℕ)) ^ S.card ≤ 1 := by
        exact pow_le_one₀ (n := S.card) (by positivity) hsqrt2η_sq_le_one
      simpa [pow_mul] using hpow_le_one'
    have him_le :
        (Complex.im
            (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
              (q := q) (R := R) η d k c S x)) ^ (2 : ℕ)
          ≤
        Complex.normSq
          (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
            (q := q) (R := R) η d k c S x) :=
      complex_im_sq_le_normSq _
    calc
      ((Real.sqrt 2 * η) ^ S.card *
          Complex.im
            (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
              (q := q) (R := R) η d k c S x)) ^ (2 : ℕ)
          =
      (Real.sqrt 2 * η) ^ (2 * S.card : ℕ) *
        (Complex.im
          (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
            (q := q) (R := R) η d k c S x)) ^ (2 : ℕ) := by
            rw [mul_pow]
            ring
      _ ≤ 1 *
        Complex.normSq
          (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
            (q := q) (R := R) η d k c S x) := by
            exact mul_le_mul hpow_le_one him_le (by positivity) (by positivity)
      _ = Complex.normSq
          (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
            (q := q) (R := R) η d k c S x) := by ring
  exact
    hmain.trans (Real.rpow_le_rpow
      (Finset.sum_nonneg fun S hS => by positivity)
      hcoeff_le
      (by positivity))

lemma gaussianMean_norm_headGaussianTailNoisySum_le_sqrt_q_add_two_mul_blockMass
    {q R : ℕ} [NeZero q]
    {η : ℝ}
    (hη0 : 0 ≤ η)
    (hηle : η ≤ 1 / Real.sqrt 2)
    (d : ℕ)
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q (R + 1)) :
    Gaussian.gaussianMean (longCodePaperGaussianDim q R)
      (fun y =>
        ‖longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
            (q := q) (R := R) η d k c x y‖ ^ (3 : ℕ))
      ≤
    (Real.sqrt q + 2) *
      (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
        (q := q) (R := R) η d k c x) ^ (3 / 2 : ℝ) := by
  let F : (Fin (longCodePaperGaussianDim q R) → ℝ) → ℂ :=
    longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
      (q := q) (R := R) η d k c x
  have hF_int :
      Integrable
        (fun y : Fin (longCodePaperGaussianDim q R) → ℝ => ‖F y‖ ^ (3 : ℕ))
        (Gaussian.gaussianPi (longCodePaperGaussianDim q R)) := by
    simpa [F] using
      integrable_absCube_longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
        (q := q) (R := R) η d k c x
  have hre_int :
      Integrable
        (fun y : Fin (longCodePaperGaussianDim q R) → ℝ => |Complex.re (F y)| ^ (3 : ℕ))
        (Gaussian.gaussianPi (longCodePaperGaussianDim q R)) := by
    refine hF_int.mono' ?_ ?_
    · exact (((measurable_longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
          (q := q) (R := R) η d k c x).re.norm.pow_const 3)).aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 3
  have him_int :
      Integrable
        (fun y : Fin (longCodePaperGaussianDim q R) → ℝ => |Complex.im (F y)| ^ (3 : ℕ))
        (Gaussian.gaussianPi (longCodePaperGaussianDim q R)) := by
    refine hF_int.mono' ?_ ?_
    · exact (((measurable_longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
          (q := q) (R := R) η d k c x).im.norm.pow_const 3)).aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 3
  have hup_int :
      Integrable
        (fun y : Fin (longCodePaperGaussianDim q R) → ℝ =>
          Real.sqrt 2 * (|Complex.re (F y)| ^ (3 : ℕ) + |Complex.im (F y)| ^ (3 : ℕ)))
        (Gaussian.gaussianPi (longCodePaperGaussianDim q R)) := by
    exact (hre_int.add him_int).const_mul (Real.sqrt 2)
  have hpoint :
      ∀ y : Fin (longCodePaperGaussianDim q R) → ℝ,
        ‖F y‖ ^ (3 : ℕ)
          ≤
        Real.sqrt 2 * (|Complex.re (F y)| ^ (3 : ℕ) + |Complex.im (F y)| ^ (3 : ℕ)) := by
    intro y
    change Complex.abs (F y) ^ (3 : ℕ)
      ≤ Real.sqrt 2 * (|Complex.re (F y)| ^ (3 : ℕ) + |Complex.im (F y)| ^ (3 : ℕ))
    exact complex_abs_cube_le_sqrt_two_mul_re_cube_add_im_cube (F y)
  have hmono :=
    gaussianMean_mono_of_integrable
      (n := longCodePaperGaussianDim q R)
      hF_int
      hup_int
      hpoint
  have hre_mean :=
    gaussianMean_abs_re_headGaussianTailNoisySum_le_blockMass
      (q := q) (R := R) hη0 hηle d k c x
  have him_mean :=
    gaussianMean_abs_im_headGaussianTailNoisySum_le_blockMass
      (q := q) (R := R) hη0 hηle d k c x
  have hmass_nonneg :
      0 ≤
        (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
          (q := q) (R := R) η d k c x) ^ (3 / 2 : ℝ) := by
    exact Real.rpow_nonneg
      (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass_nonneg
        (q := q) (R := R) η d k c x)
      _
  calc
    Gaussian.gaussianMean (longCodePaperGaussianDim q R)
      (fun y => ‖F y‖ ^ (3 : ℕ))
      ≤
    Gaussian.gaussianMean (longCodePaperGaussianDim q R)
      (fun y =>
        Real.sqrt 2 * (|Complex.re (F y)| ^ (3 : ℕ) + |Complex.im (F y)| ^ (3 : ℕ))) := hmono
    _ =
      Real.sqrt 2 *
        (Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun y => |Complex.re (F y)| ^ (3 : ℕ))
          +
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun y => |Complex.im (F y)| ^ (3 : ℕ))) := by
          have hadd :
              ∫ a : Fin (longCodePaperGaussianDim q R) → ℝ,
                  |Complex.re (F a)| ^ (3 : ℕ) + |Complex.im (F a)| ^ (3 : ℕ)
                ∂(Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1))
                =
              (∫ a : Fin (longCodePaperGaussianDim q R) → ℝ,
                  |Complex.re (F a)| ^ (3 : ℕ)
                ∂(Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)))
                +
              (∫ a : Fin (longCodePaperGaussianDim q R) → ℝ,
                  |Complex.im (F a)| ^ (3 : ℕ)
                ∂(Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1))) := by
                simpa [Gaussian.gaussianPi] using (MeasureTheory.integral_add hre_int him_int)
          unfold Gaussian.gaussianMean _root_.gaussianMean
          rw [MeasureTheory.integral_const_mul, hadd]
    _ ≤
      Real.sqrt 2 *
        ((longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
            (q := q) (R := R) η d k c x) ^ (3 / 2 : ℝ)
          +
        (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
            (q := q) (R := R) η d k c x) ^ (3 / 2 : ℝ)) := by
          exact mul_le_mul_of_nonneg_left (add_le_add hre_mean him_mean) (by positivity)
    _ = (2 * Real.sqrt 2) *
        (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
          (q := q) (R := R) η d k c x) ^ (3 / 2 : ℝ) := by
          ring
    _ ≤
      (Real.sqrt q + 2) *
        (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
          (q := q) (R := R) η d k c x) ^ (3 / 2 : ℝ) := by
          exact mul_le_mul_of_nonneg_right
            (two_sqrt_two_le_sqrt_q_add_two q)
            hmass_nonneg
