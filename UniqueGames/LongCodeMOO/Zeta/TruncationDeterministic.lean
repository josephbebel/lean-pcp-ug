import UniqueGames.LongCodeMOO.Coordinates.LowDegreeProjection
import Slice.Harmonic.L2Orthogonality

/-!
# Degree truncation on the cube

The cube-side half of the degree-truncation step in the Mossel–O'Donnell–Oleszkiewicz (MOO)
analysis of the long-code test. For `h : [q]^R → [0, 1]` and `0 ≤ γ ≤ 1`:

* the noise operator `T_{1-γ}` maps `[0, 1]`-valued functions to `[0, 1]`-valued functions;
* `T_{1-γ} h` is the sum of its degree-`≤ d` part `longCodeSmoothedLowDegreePart γ d h` and its
  high-degree part `longCodeSmoothedHighDegreePart γ d h`;
* the low-degree part is within the absolute value of the high-degree part of `[0, 1]`;
* hence the average squared distance of the low-degree part to `[0, 1]` is at most
  `exp(-2γ(d+1)) · Var h`, and at most `exp(-γ d)`.
-/

namespace UniqueGames
section

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

lemma longCodeCoordKernel_nonneg
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x y : LongCodeValue q) :
    0 ≤ longCodeCoordKernel (q := q) ρ x y := by
  by_cases hxy : y = x
  · simp [longCodeCoordKernel, hxy]
    have hsub : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
    have hdiv : 0 ≤ (1 - ρ) / (q : ℝ) := by positivity
    nlinarith
  · simp [longCodeCoordKernel, hxy, div_nonneg, sub_nonneg.mpr hρ1]

lemma longCodeKernel_nonneg
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x y : LongCodePoint q R) :
    0 ≤ longCodeKernel (q := q) (R := R) ρ x y := by
  unfold longCodeKernel
  exact Finset.prod_nonneg fun i _ =>
    longCodeCoordKernel_nonneg (q := q) hρ0 hρ1 (x i) (y i)

theorem longCodeNoise_nonneg_of_nonneg
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {h : LongCodeRealFunc q R} (hh0 : ∀ x, 0 ≤ h x) (x : LongCodePoint q R) :
    0 ≤ longCodeNoise (q := q) (R := R) ρ h x := by
  unfold longCodeNoise
  exact Finset.sum_nonneg fun y _ =>
    mul_nonneg (longCodeKernel_nonneg (q := q) (R := R) hρ0 hρ1 x y) (hh0 y)

theorem longCodeNoise_le_one_of_le_one
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {h : LongCodeRealFunc q R} (hh1 : ∀ x, h x ≤ 1) (x : LongCodePoint q R) :
    longCodeNoise (q := q) (R := R) ρ h x ≤ 1 := by
  calc
    longCodeNoise (q := q) (R := R) ρ h x
      = ∑ y : LongCodePoint q R, longCodeKernel (q := q) (R := R) ρ x y * h y := by
          rfl
    _ ≤ ∑ y : LongCodePoint q R, longCodeKernel (q := q) (R := R) ρ x y * 1 := by
          refine Finset.sum_le_sum ?_
          intro y hy
          exact mul_le_mul_of_nonneg_left (hh1 y) <|
            longCodeKernel_nonneg (q := q) (R := R) hρ0 hρ1 x y
    _ = ∑ y : LongCodePoint q R, longCodeKernel (q := q) (R := R) ρ x y := by
          simp
    _ = 1 := sum_longCodeKernel_eq_one (q := q) (R := R) ρ x

theorem longCodeNoise_mem_unitInterval_of_unitInterval
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {h : LongCodeRealFunc q R} (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1)
    (x : LongCodePoint q R) :
    0 ≤ longCodeNoise (q := q) (R := R) ρ h x ∧
      longCodeNoise (q := q) (R := R) ρ h x ≤ 1 := by
  exact ⟨longCodeNoise_nonneg_of_nonneg (q := q) (R := R) hρ0 hρ1 hh0 x,
    longCodeNoise_le_one_of_le_one (q := q) (R := R) hρ0 hρ1 hh1 x⟩

lemma longCodeNoiseC_add
    {q R : ℕ} [NeZero q] (ρ : ℝ) (f g : LongCodeComplexFunc q R) :
    longCodeNoiseC (q := q) (R := R) ρ (fun x => f x + g x)
      =
    fun x => longCodeNoiseC (q := q) (R := R) ρ f x +
      longCodeNoiseC (q := q) (R := R) ρ g x := by
  ext x
  unfold longCodeNoiseC
  simp [mul_add, Finset.sum_add_distrib]

/-- The smoothed low-degree part of `h`: the real part of `T_{1-γ}` applied to the degree-`≤ d` part
of `h`. -/
def longCodeSmoothedLowDegreePart
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    LongCodeRealFunc q R :=
  fun x =>
    Complex.re <|
      longCodeNoiseC (q := q) (R := R) (1 - γ)
        (longCodeLowDegreePartC (q := q) (R := R) d (longCodeComplexify h)) x

/-- The smoothed high-degree part of `h`: the real part of `T_{1-γ}` applied to the degree-`> d`
part of `h`. -/
def longCodeSmoothedHighDegreePart
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    LongCodeRealFunc q R :=
  fun x =>
    Complex.re <|
      longCodeNoiseC (q := q) (R := R) (1 - γ)
        (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify h)) x

/-- The smoothed low- and high-degree parts of `h` add up to `T_{1-γ} h`. -/
theorem longCodeSmoothedLowDegreePart_add_highDegreePart
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R) :
    longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x +
      longCodeSmoothedHighDegreePart (q := q) (R := R) γ d h x
      =
    longCodeNoise (q := q) (R := R) (1 - γ) h x := by
  unfold longCodeSmoothedLowDegreePart longCodeSmoothedHighDegreePart
  rw [← Complex.add_re]
  have hsplit :
      longCodeNoiseC (q := q) (R := R) (1 - γ)
          (longCodeLowDegreePartC (q := q) (R := R) d (longCodeComplexify h)) x +
        longCodeNoiseC (q := q) (R := R) (1 - γ)
          (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify h)) x
        =
      longCodeNoiseC (q := q) (R := R) (1 - γ) (longCodeComplexify h) x := by
    calc
      longCodeNoiseC (q := q) (R := R) (1 - γ)
          (longCodeLowDegreePartC (q := q) (R := R) d (longCodeComplexify h)) x +
        longCodeNoiseC (q := q) (R := R) (1 - γ)
          (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify h)) x
          =
      longCodeNoiseC (q := q) (R := R) (1 - γ)
        (fun y =>
          longCodeLowDegreePartC (q := q) (R := R) d (longCodeComplexify h) y +
            longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify h) y) x := by
              symm
              simpa using congrFun
                (longCodeNoiseC_add (q := q) (R := R) (1 - γ)
                  (longCodeLowDegreePartC (q := q) (R := R) d (longCodeComplexify h))
                  (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify h))) x
      _ = longCodeNoiseC (q := q) (R := R) (1 - γ) (longCodeComplexify h) x := by
            congr 1
            ext y
            exact longCodeLowDegreePartC_add_highDegreePartC
              (q := q) (R := R) d (longCodeComplexify h) y
  rw [hsplit, longCodeNoiseC_complexify_eq]
  simp [longCodeComplexify]

lemma distToUnitInterval_eq_zero_of_mem_unitInterval {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Gaussian.distToUnitInterval x = 0 := by
  unfold Gaussian.distToUnitInterval
  split_ifs with hxneg hxgt
  · linarith
  · linarith
  · rfl

lemma distToUnitInterval_le_abs_sub_of_mem_unitInterval {x y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Gaussian.distToUnitInterval x ≤ |x - y| := by
  have hyzero : Gaussian.distToUnitInterval y = 0 :=
    distToUnitInterval_eq_zero_of_mem_unitInterval hy0 hy1
  have hlip := _root_.Gaussian.distToUnitInterval_lipschitz.dist_le_mul x y
  simp only [Real.dist_eq, hyzero, sub_zero] at hlip
  have hnonneg : 0 ≤ Gaussian.distToUnitInterval x := Gaussian.distToUnitInterval_nonneg x
  simpa [abs_of_nonneg hnonneg, abs_sub_comm] using hlip

/-- For `[0, 1]`-valued `h` and `0 ≤ γ ≤ 1`, the distance of the smoothed low-degree part to
`[0, 1]` is at most the absolute value of the smoothed high-degree part, pointwise. -/
theorem distToUnitInterval_smoothedLowDegreePart_le_abs_high
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) {h : LongCodeRealFunc q R}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1)
    (x : LongCodePoint q R) :
    Gaussian.distToUnitInterval (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)
      ≤
    |longCodeSmoothedHighDegreePart (q := q) (R := R) γ d h x| := by
  let y := longCodeNoise (q := q) (R := R) (1 - γ) h x
  have hy_mem : 0 ≤ y ∧ y ≤ 1 := by
    refine longCodeNoise_mem_unitInterval_of_unitInterval (q := q) (R := R)
      ?_ ?_ hh0 hh1 x
    · linarith
    · linarith
  have hsplit :=
    longCodeSmoothedLowDegreePart_add_highDegreePart (q := q) (R := R) γ d h x
  have hdist :=
    distToUnitInterval_le_abs_sub_of_mem_unitInterval hy_mem.1 hy_mem.2
      (x := longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x) (y := y)
  calc
    Gaussian.distToUnitInterval (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)
      ≤
    |longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x - y| := hdist
    _ =
      |longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x -
        (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x +
          longCodeSmoothedHighDegreePart (q := q) (R := R) γ d h x)| := by
      rw [show y =
          longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x +
            longCodeSmoothedHighDegreePart (q := q) (R := R) γ d h x by
            simpa [y] using hsplit.symm]
    _ = |longCodeSmoothedHighDegreePart (q := q) (R := R) γ d h x| := by
      ring_nf
      rw [abs_neg]

lemma sq_smoothedHighDegreePart_le_normSq
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R) :
    (longCodeSmoothedHighDegreePart (q := q) (R := R) γ d h x) ^ 2
      ≤
    Complex.normSq
      (longCodeNoiseC (q := q) (R := R) (1 - γ)
        (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify h)) x) := by
  unfold longCodeSmoothedHighDegreePart
  simpa [pow_two] using
    Complex.re_sq_le_normSq
      (longCodeNoiseC (q := q) (R := R) (1 - γ)
        (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify h)) x)

theorem avg_sq_smoothedHighDegreePart_le_exp
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    Probability.avg (fun x : LongCodePoint q R =>
        (longCodeSmoothedHighDegreePart (q := q) (R := R) γ d h x) ^ 2)
      ≤
    Real.exp (-2 * γ * (d + 1)) * longCodeVariance h := by
  have hpoint :
      Probability.avg (fun x : LongCodePoint q R =>
        (longCodeSmoothedHighDegreePart (q := q) (R := R) γ d h x) ^ 2)
        ≤
      Probability.avg (fun x : LongCodePoint q R =>
        Complex.normSq
          (longCodeNoiseC (q := q) (R := R) (1 - γ)
            (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify h)) x)) := by
    exact Slice.avg_le_avg_of_mono fun x _ =>
      sq_smoothedHighDegreePart_le_normSq (q := q) (R := R) γ d h x
  have hnorm :
      Probability.avg (fun x : LongCodePoint q R =>
        Complex.normSq
          (longCodeNoiseC (q := q) (R := R) (1 - γ)
            (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify h)) x))
        =
      longCodeSmoothedHighDegreeFourierMass (q := q) (R := R) (1 - γ) d h := by
    have hreal :
        ((Fintype.card (LongCodePoint q R) : ℝ)⁻¹) *
            ∑ x : LongCodePoint q R,
              Complex.normSq
                (longCodeNoiseC (q := q) (R := R) (1 - γ)
                  (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify h)) x)
          =
        longCodeSmoothedHighDegreeFourierMass (q := q) (R := R) (1 - γ) d h := by
      have hcomplex :
          ((((Fintype.card (LongCodePoint q R) : ℝ)⁻¹) *
              ∑ x : LongCodePoint q R,
                Complex.normSq
                  (longCodeNoiseC (q := q) (R := R) (1 - γ)
                    (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify h)) x)) : ℂ)
            =
          (longCodeSmoothedHighDegreeFourierMass
            (q := q) (R := R) (1 - γ) d h : ℂ) := by
        calc
          ((((Fintype.card (LongCodePoint q R) : ℝ)⁻¹) *
              ∑ x : LongCodePoint q R,
                Complex.normSq
                  (longCodeNoiseC (q := q) (R := R) (1 - γ)
                    (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify h)) x)) : ℂ)
              =
            ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
              ∑ x : LongCodePoint q R,
                longCodeNoiseC (q := q) (R := R) (1 - γ)
                    (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify h)) x *
                  conj
                    (longCodeNoiseC (q := q) (R := R) (1 - γ)
                      (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify h)) x) := by
                push_cast
                congr 1
                refine Finset.sum_congr rfl ?_
                intro x hx
                simpa using
                  (Complex.mul_conj
                    (longCodeNoiseC (q := q) (R := R) (1 - γ)
                      (longCodeHighDegreePartC (q := q) (R := R) d
                        (longCodeComplexify h)) x)).symm
          _ =
            (longCodeSmoothedHighDegreeFourierMass
              (q := q) (R := R) (1 - γ) d h : ℂ) := by
            rw [longCodeNoiseC_highDegreePartC_l2_eq]
            unfold longCodeSmoothedHighDegreeFourierMass
            refine congrArg (fun t : ℝ => (t : ℂ)) ?_
            refine Finset.sum_congr rfl ?_
            intro α hα
            rw [Complex.normSq_mul, show (((1 - γ : ℝ) : ℂ) ^ longCodeDegree (q := q) α) =
                (((1 - γ) ^ longCodeDegree (q := q) α : ℝ) : ℂ) by simp, Complex.normSq_ofReal]
            ring
      exact_mod_cast hcomplex
    simpa [Probability.avg, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hreal
  calc
    Probability.avg (fun x : LongCodePoint q R =>
        (longCodeSmoothedHighDegreePart (q := q) (R := R) γ d h x) ^ 2)
      ≤
    Probability.avg (fun x : LongCodePoint q R =>
        Complex.normSq
          (longCodeNoiseC (q := q) (R := R) (1 - γ)
            (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify h)) x)) := hpoint
    _ =
      longCodeSmoothedHighDegreeFourierMass (q := q) (R := R) (1 - γ) d h := hnorm
    _ ≤ Real.exp (-2 * γ * (d + 1)) * longCodeVariance h := by
          exact longCodeNoiseC_highDegreePartC_l2_le_exp
            (q := q) (R := R) γ d h hγ0 hγ1

/-- For `[0, 1]`-valued `h` and `0 ≤ γ ≤ 1`, the average squared distance of the smoothed low-degree
part to `[0, 1]` is at most `exp(-2γ(d+1)) · Var h`. -/
theorem avg_distToUnitInterval_sq_smoothedLowDegreePart_le_exp
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) {h : LongCodeRealFunc q R}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1) :
    Probability.avg (fun x : LongCodePoint q R =>
        (Gaussian.distToUnitInterval
          (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) ^ 2)
      ≤
    Real.exp (-2 * γ * (d + 1)) * longCodeVariance h := by
  calc
    Probability.avg (fun x : LongCodePoint q R =>
        (Gaussian.distToUnitInterval
          (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) ^ 2)
      ≤
    Probability.avg (fun x : LongCodePoint q R =>
        |longCodeSmoothedHighDegreePart (q := q) (R := R) γ d h x| ^ 2) := by
          exact Slice.avg_le_avg_of_mono fun x _ => by
            have hx :=
              distToUnitInterval_smoothedLowDegreePart_le_abs_high
                (q := q) (R := R) γ d hγ0 hγ1 hh0 hh1 x
            have hxsq :
                (Gaussian.distToUnitInterval
                  (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) ^ 2
                  ≤
                |longCodeSmoothedHighDegreePart (q := q) (R := R) γ d h x| ^ 2 := by
              nlinarith [Gaussian.distToUnitInterval_nonneg
                (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x),
                abs_nonneg (longCodeSmoothedHighDegreePart (q := q) (R := R) γ d h x), hx]
            exact hxsq
    _ =
      Probability.avg (fun x : LongCodePoint q R =>
        (longCodeSmoothedHighDegreePart (q := q) (R := R) γ d h x) ^ 2) := by
          congr 1
          ext x
          rw [sq_abs]
    _ ≤ Real.exp (-2 * γ * (d + 1)) * longCodeVariance h :=
          avg_sq_smoothedHighDegreePart_le_exp (q := q) (R := R) γ d h hγ0 hγ1

lemma longCodeVariance_le_one_of_unitInterval
    {q R : ℕ} [NeZero q] {h : LongCodeRealFunc q R}
    (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1) :
    longCodeVariance h ≤ 1 := by
  unfold longCodeVariance longCodeMean
  have hsq_le :
      Probability.avg (fun x : LongCodePoint q R => (h x) ^ 2) ≤ 1 := by
    calc
      Probability.avg (fun x : LongCodePoint q R => (h x) ^ 2)
        ≤ Probability.avg (fun x : LongCodePoint q R => h x) := by
            exact Slice.avg_le_avg_of_mono fun x _ =>
              sq_le_self_of_unit_interval (hh0 x) (hh1 x)
      _ ≤ Probability.avg (fun _ : LongCodePoint q R => (1 : ℝ)) := by
            exact Slice.avg_le_avg_of_mono fun x _ => hh1 x
      _ = 1 := by simp [Probability.avg]
  have hmean_sq_nonneg : 0 ≤ (Probability.avg h) ^ 2 := sq_nonneg _
  linarith

/-- For `[0, 1]`-valued `h` and `0 ≤ γ ≤ 1`, the average squared distance of the smoothed low-degree
part to `[0, 1]` is at most `exp(-γ d)`. -/
theorem avg_distToUnitInterval_sq_smoothedLowDegreePart_le_noteExp
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) {h : LongCodeRealFunc q R}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1) :
    Probability.avg (fun x : LongCodePoint q R =>
        (Gaussian.distToUnitInterval
          (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) ^ 2)
      ≤
    Real.exp (-γ * d) := by
  have htail :
      Real.exp (-2 * γ * (d + 1)) * longCodeVariance h ≤ Real.exp (-γ * d) := by
    have hexp : Real.exp (-2 * γ * (d + 1)) ≤ Real.exp (-γ * d) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hvar : longCodeVariance h ≤ 1 :=
      longCodeVariance_le_one_of_unitInterval (q := q) (R := R) hh0 hh1
    calc
      Real.exp (-2 * γ * (d + 1)) * longCodeVariance h
        ≤ Real.exp (-2 * γ * (d + 1)) * 1 := by
            gcongr
      _ ≤ Real.exp (-γ * d) := by
            simpa using hexp
  exact le_trans
    (avg_distToUnitInterval_sq_smoothedLowDegreePart_le_exp
      (q := q) (R := R) γ d hγ0 hγ1 hh0 hh1)
    htail

end

end
end UniqueGames
