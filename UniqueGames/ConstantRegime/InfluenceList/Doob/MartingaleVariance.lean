import UniqueGames.ConstantRegime.InfluenceList.Doob.TailProfileBound
import UniqueGames.ConstantRegime.InfluenceList.Smoothed.TailProfileTensorization

/-!
# Doob martingale variance identities for long-code reveals

This file proves the finite martingale identity behind Rao's influence step:
the averaged conditional variance of the `k`th Doob fiber is exactly the
increase in the second moment of the reveal martingale from `k` to `k + 1`.

These identities are intentionally separate from the tail-profile bound file,
so later influence-domination work can use them without editing that file.
-/

namespace UniqueGames.ConstantRegime
open Probability Gaussian

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

/-- Squared norm of a real scalar power multiplying a complex coefficient. -/
theorem complex_normSq_real_pow_mul (lam : ℝ) (n : ℕ) (z : ℂ) :
    Complex.normSq (((lam : ℂ) ^ n) * z) =
      (lam ^ (2 : ℕ)) ^ n * Complex.normSq z := by
  rw [Complex.normSq_mul]
  have hpow :
      Complex.normSq ((lam : ℂ) ^ n) = (lam ^ (2 : ℕ)) ^ n := by
    induction n with
    | zero =>
        simp
    | succ n ih =>
        have hbase : Complex.normSq (lam : ℂ) = lam * lam := by
          simp
        rw [pow_succ, Complex.normSq_mul, ih, hbase, pow_succ]
        ring
  rw [hpow]

/-- Fourier coefficients of the real long-code noise operator. -/
theorem longCodeFourierCoeffReal_noise_eq
    {q R : ℕ} [NeZero q] (lam : ℝ)
    (h : LongCodeRealFunc q R) (α : LongCodePoint q R) :
    longCodeFourierCoeffReal (q := q) (R := R)
        (longCodeNoise (q := q) (R := R) lam h) α
      =
    ((lam : ℂ) ^ longCodeDegree (q := q) α) *
      longCodeFourierCoeffReal (q := q) (R := R) h α := by
  unfold longCodeFourierCoeffReal
  rw [← longCodeNoiseC_complexify_eq (q := q) (R := R) lam h]
  rw [longCodeNoiseC_fourierCoeff_eq]

/--
Full coordinate influence of a smoothed long-code endpoint is exactly the
weighted influence of the unsmoothed endpoint with squared noise eigenvalue.

The low-degree cutoff is `R`, hence it keeps every long-code Fourier character.
-/
theorem longCodeLowDegreeInfluence_card_noise_eq_weightedInfluence
    {q R : ℕ} [NeZero q] (lam : ℝ)
    (h : LongCodeRealFunc q R) (i : Fin R) :
    longCodeLowDegreeInfluence (q := q) (R := R) R
        (longCodeNoise (q := q) (R := R) lam h) i
      =
    longCodeWeightedInfluence (q := q) (R := R) (lam ^ (2 : ℕ)) h i := by
  unfold longCodeLowDegreeInfluence longCodeWeightedInfluence
  simp_rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro α _hα
  have hdeg_le : longCodeDegree (q := q) α ≤ R := by
    simpa [longCodeDegree] using
      (Finset.card_le_univ (s := longCodeSupport (q := q) α))
  by_cases hi : α i ≠ 0
  · simp [hi, hdeg_le, longCodeFourierCoeffReal_noise_eq,
      complex_normSq_real_pow_mul]
  · simp [hi]

/-- Uniform averages commute with negation. -/
theorem avg_neg
    {α : Type*} [Fintype α] (f : α → ℝ) :
    Probability.avg (fun x : α => -f x) = -Probability.avg f := by
  unfold Probability.avg
  rw [Finset.sum_neg_distrib]
  ring

/-- Finite Jensen/Cauchy-Schwarz for the square function under uniform average. -/
theorem sq_avg_le_avg_sq
    {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (Probability.avg f) ^ (2 : ℕ) ≤ Probability.avg (fun x : α => f x ^ (2 : ℕ)) := by
  have hpos :
      Probability.avg f ≤
        Real.sqrt (Probability.avg (fun x : α => f x ^ (2 : ℕ))) := by
    have hcs :=
      avg_mul_le_sqrt_avg_sq_mul_sqrt_avg_sq
        (Ω := α) f (fun _x : α => (1 : ℝ))
    have hleft :
        Probability.avg (fun ω : α => f ω * 1) = Probability.avg f := by
      refine Probability.avg_eq_of_const ?_
      intro ω
      ring
    have hone :
        Probability.avg (fun _ω : α => (1 : ℝ) ^ (2 : ℕ)) = 1 := by
      simpa using (avg_const (α := α) (c := (1 : ℝ)))
    rw [hleft, hone] at hcs
    simpa using hcs
  have hneg :
      -Probability.avg f ≤
        Real.sqrt (Probability.avg (fun x : α => f x ^ (2 : ℕ))) := by
    have hcs :=
      avg_mul_le_sqrt_avg_sq_mul_sqrt_avg_sq
        (Ω := α) (fun x : α => -f x) (fun _x : α => (1 : ℝ))
    have hleft :
        Probability.avg (fun ω : α => -f ω * 1) = -Probability.avg f := by
      calc
        Probability.avg (fun ω : α => -f ω * 1)
            = Probability.avg (fun ω : α => -f ω) := by
              refine Probability.avg_eq_of_const ?_
              intro ω
              ring
        _ = -Probability.avg f := avg_neg f
    have hsq :
        Probability.avg (fun ω : α => (-f ω) ^ (2 : ℕ)) =
          Probability.avg (fun ω : α => f ω ^ (2 : ℕ)) := by
      refine Probability.avg_eq_of_const ?_
      intro ω
      ring
    have hone :
        Probability.avg (fun _ω : α => (1 : ℝ) ^ (2 : ℕ)) = 1 := by
      simpa using (avg_const (α := α) (c := (1 : ℝ)))
    rw [hleft, hsq, hone] at hcs
    simpa using hcs
  have havg_sq_nonneg :
      0 ≤ Probability.avg (fun x : α => f x ^ (2 : ℕ)) :=
    Probability.avg_nonneg fun x : α => sq_nonneg (f x)
  have habs :
      |Probability.avg f| ≤
        Real.sqrt (Probability.avg (fun x : α => f x ^ (2 : ℕ))) := by
    rw [abs_le]
    constructor
    · linarith [Real.sqrt_nonneg (Probability.avg (fun x : α => f x ^ (2 : ℕ)))]
    · exact hpos
  calc
    (Probability.avg f) ^ (2 : ℕ)
        = |Probability.avg f| ^ (2 : ℕ) := by
          rw [sq_abs]
    _ ≤ (Real.sqrt (Probability.avg (fun x : α => f x ^ (2 : ℕ)))) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = Probability.avg (fun x : α => f x ^ (2 : ℕ)) :=
          Real.sq_sqrt havg_sq_nonneg

/--
Swapping the revealed prefix between two independent long-code points is an
involution.  This packages the fact that prefix reveal preserves the uniform
law of a point.
-/
def longCodePrefixRevealSwapEquiv
    {q R : ℕ} [NeZero q] (k : ℕ) :
    (LongCodePoint q R × LongCodePoint q R) ≃
      (LongCodePoint q R × LongCodePoint q R) where
  toFun p :=
    (longCodePrefixRevealPoint (q := q) (R := R) k p.1 p.2,
      longCodePrefixRevealPoint (q := q) (R := R) k p.2 p.1)
  invFun p :=
    (longCodePrefixRevealPoint (q := q) (R := R) k p.1 p.2,
      longCodePrefixRevealPoint (q := q) (R := R) k p.2 p.1)
  left_inv p := by
    rcases p with ⟨x, z⟩
    apply Prod.ext
    · funext j
      by_cases hj : j.1 < k
      · simp [longCodePrefixRevealPoint, mooReplacePrefix, hj]
      · simp [longCodePrefixRevealPoint, mooReplacePrefix, hj]
    · funext j
      by_cases hj : j.1 < k
      · simp [longCodePrefixRevealPoint, mooReplacePrefix, hj]
      · simp [longCodePrefixRevealPoint, mooReplacePrefix, hj]
  right_inv p := by
    rcases p with ⟨x, z⟩
    apply Prod.ext
    · funext j
      by_cases hj : j.1 < k
      · simp [longCodePrefixRevealPoint, mooReplacePrefix, hj]
      · simp [longCodePrefixRevealPoint, mooReplacePrefix, hj]
    · funext j
      by_cases hj : j.1 < k
      · simp [longCodePrefixRevealPoint, mooReplacePrefix, hj]
      · simp [longCodePrefixRevealPoint, mooReplacePrefix, hj]

/-- Averaging a function after a prefix reveal gives its ordinary uniform average. -/
theorem avg_avg_longCodePrefixRevealPoint_eq_avg
    {q R : ℕ} [NeZero q] (k : ℕ)
    (H : LongCodeRealFunc q R) :
    Probability.avg (fun x : LongCodePoint q R =>
        Probability.avg (fun z : LongCodePoint q R =>
          H (longCodePrefixRevealPoint (q := q) (R := R) k x z)))
      =
    Probability.avg H := by
  calc
    Probability.avg (fun x : LongCodePoint q R =>
        Probability.avg (fun z : LongCodePoint q R =>
          H (longCodePrefixRevealPoint (q := q) (R := R) k x z)))
        =
      Probability.avg (fun p : LongCodePoint q R × LongCodePoint q R =>
        H (longCodePrefixRevealPoint (q := q) (R := R) k p.1 p.2)) := by
        exact avg_avg_eq_avg_prod
          (fun x : LongCodePoint q R => fun z : LongCodePoint q R =>
            H (longCodePrefixRevealPoint (q := q) (R := R) k x z))
    _ =
      Probability.avg (fun p : LongCodePoint q R × LongCodePoint q R => H p.1) := by
        exact avg_equiv
          (longCodePrefixRevealSwapEquiv (q := q) (R := R) k)
          (fun p : LongCodePoint q R × LongCodePoint q R =>
            H (longCodePrefixRevealPoint (q := q) (R := R) k p.1 p.2))
          (fun p : LongCodePoint q R × LongCodePoint q R => H p.1)
          (fun _p => rfl)
    _ =
      Probability.avg (fun x : LongCodePoint q R =>
        Probability.avg (fun _z : LongCodePoint q R => H x)) := by
        exact (avg_avg_eq_avg_prod
          (fun x : LongCodePoint q R => fun _z : LongCodePoint q R => H x)).symm
    _ = Probability.avg H := by
        refine Probability.avg_eq_of_const ?_
        intro x
        simpa using
          (avg_const (α := LongCodePoint q R) (c := H x))

/-- Updating the next hidden coordinate commutes with the `k`-prefix reveal. -/
theorem longCodePrefixRevealPoint_update_hidden
    {q R : ℕ} [NeZero q] (k : ℕ) (hk : k < R)
    (x z : LongCodePoint q R) (a : LongCodeValue q) :
    longCodePrefixRevealPoint (q := q) (R := R) k x
        (Function.update z ⟨k, hk⟩ a)
      =
    Function.update
      (longCodePrefixRevealPoint (q := q) (R := R) k x z) ⟨k, hk⟩ a := by
  funext j
  by_cases hji : j = ⟨k, hk⟩
  · subst hji
    simp [longCodePrefixRevealPoint, mooReplacePrefix]
  · by_cases hjlt : j.1 < k
    · simp [longCodePrefixRevealPoint, mooReplacePrefix, Function.update, hji, hjlt]
    · simp [longCodePrefixRevealPoint, mooReplacePrefix, Function.update, hji, hjlt]

/-- Variance along one coordinate fiber, centered by that fiber's mean. -/
def longCodeCoordinateFiberVariance
    {q R : ℕ} [NeZero q] (F : LongCodeRealFunc q R) (i : Fin R)
    (x : LongCodePoint q R) : ℝ :=
  Probability.avg (fun a : LongCodeValue q =>
    (F (Function.update x i a) -
      Probability.avg (fun b : LongCodeValue q => F (Function.update x i b))) ^ (2 : ℕ))

/-- Global average of one-coordinate fiber variances. -/
def longCodeCoordinateVarianceAvg
    {q R : ℕ} [NeZero q] (F : LongCodeRealFunc q R) (i : Fin R) : ℝ :=
  Probability.avg (fun x : LongCodePoint q R =>
    longCodeCoordinateFiberVariance (q := q) (R := R) F i x)

/--
The Doob variance gained at coordinate `k` is at most the ordinary coordinate
fiber variance of the endpoint function.  This is the finite `L²` contraction
step in Rao's martingale/influence argument.
-/
theorem longCodeDoobFiberVarianceUniformAvg_le_coordinateVarianceAvg
    {q R : ℕ} [NeZero q] (k : ℕ) (hk : k < R)
    (F : LongCodeRealFunc q R) :
    Probability.avg (fun x : LongCodePoint q R =>
        longCodeDoobFiberVariance (q := q) (R := R) k hk F x)
      ≤
    longCodeCoordinateVarianceAvg (q := q) (R := R) F ⟨k, hk⟩ := by
  let i : Fin R := ⟨k, hk⟩
  let fiberDiff : LongCodePoint q R → LongCodeValue q → LongCodePoint q R → ℝ :=
    fun x a z =>
      F (longCodePrefixRevealPoint (q := q) (R := R) k x
          (Function.update z i a)) -
        Probability.avg (fun b : LongCodeValue q =>
          F (longCodePrefixRevealPoint (q := q) (R := R) k x
            (Function.update z i b)))
  have hincr :
      ∀ x : LongCodePoint q R, ∀ a : LongCodeValue q,
        longCodeDoobFiberIncrement (q := q) (R := R) k hk F x a =
          Probability.avg (fun z : LongCodePoint q R => fiberDiff x a z) := by
    intro x a
    have hbase :
        Probability.avg (fun z : LongCodePoint q R =>
            F (longCodePrefixRevealPoint (q := q) (R := R) k x z))
          =
        Probability.avg (fun z : LongCodePoint q R =>
          Probability.avg (fun b : LongCodeValue q =>
            F (longCodePrefixRevealPoint (q := q) (R := R) k x
              (Function.update z i b)))) := by
      symm
      exact avg_avg_update_eq_avg
        (q := q) (R := R) i
        (fun z : LongCodePoint q R =>
          F (longCodePrefixRevealPoint (q := q) (R := R) k x z))
    calc
      longCodeDoobFiberIncrement (q := q) (R := R) k hk F x a
          =
        Probability.avg (fun z : LongCodePoint q R =>
            F (longCodePrefixRevealPoint (q := q) (R := R) k x
              (Function.update z i a))) -
          Probability.avg (fun z : LongCodePoint q R =>
            F (longCodePrefixRevealPoint (q := q) (R := R) k x z)) := by
          simp [longCodeDoobFiberIncrement, longCodeDoobReveal, i,
            longCodePrefixRevealPoint_succ_update]
      _ =
        Probability.avg (fun z : LongCodePoint q R =>
            F (longCodePrefixRevealPoint (q := q) (R := R) k x
              (Function.update z i a))) -
          Probability.avg (fun z : LongCodePoint q R =>
            Probability.avg (fun b : LongCodeValue q =>
              F (longCodePrefixRevealPoint (q := q) (R := R) k x
                (Function.update z i b)))) := by
          rw [hbase]
      _ =
        Probability.avg (fun z : LongCodePoint q R => fiberDiff x a z) := by
          rw [longCodeAvg_sub]
  have hpoint :
      ∀ x : LongCodePoint q R, ∀ a : LongCodeValue q,
        longCodeDoobFiberIncrement (q := q) (R := R) k hk F x a ^ (2 : ℕ)
          ≤
        Probability.avg (fun z : LongCodePoint q R => fiberDiff x a z ^ (2 : ℕ)) := by
    intro x a
    rw [hincr x a]
    exact sq_avg_le_avg_sq (fun z : LongCodePoint q R => fiberDiff x a z)
  have hlocal :
      ∀ x z : LongCodePoint q R,
        Probability.avg (fun a : LongCodeValue q => fiberDiff x a z ^ (2 : ℕ))
          =
        longCodeCoordinateFiberVariance (q := q) (R := R) F i
          (longCodePrefixRevealPoint (q := q) (R := R) k x z) := by
    intro x z
    have hmean :
        Probability.avg (fun b : LongCodeValue q =>
            F (longCodePrefixRevealPoint (q := q) (R := R) k x
              (Function.update z i b)))
          =
        Probability.avg (fun b : LongCodeValue q =>
          F (Function.update
            (longCodePrefixRevealPoint (q := q) (R := R) k x z) i b)) := by
      refine Probability.avg_eq_of_const ?_
      intro b
      rw [longCodePrefixRevealPoint_update_hidden (q := q) (R := R) k hk x z b]
    unfold longCodeCoordinateFiberVariance
    refine Probability.avg_eq_of_const (α := LongCodeValue q) ?_
    intro a
    simp [fiberDiff, i, hmean,
      longCodePrefixRevealPoint_update_hidden (q := q) (R := R) k hk x z a]
  calc
    Probability.avg (fun x : LongCodePoint q R =>
        longCodeDoobFiberVariance (q := q) (R := R) k hk F x)
        =
      Probability.avg (fun x : LongCodePoint q R =>
        Probability.avg (fun a : LongCodeValue q =>
          longCodeDoobFiberIncrement (q := q) (R := R) k hk F x a ^ (2 : ℕ))) := by
        rfl
    _ ≤
      Probability.avg (fun x : LongCodePoint q R =>
        Probability.avg (fun a : LongCodeValue q =>
          Probability.avg (fun z : LongCodePoint q R => fiberDiff x a z ^ (2 : ℕ)))) := by
        exact longCodeAvg_le_of_pointwise fun x =>
          longCodeAvg_le_of_pointwise fun a => hpoint x a
    _ =
      Probability.avg (fun x : LongCodePoint q R =>
        Probability.avg (fun z : LongCodePoint q R =>
          Probability.avg (fun a : LongCodeValue q => fiberDiff x a z ^ (2 : ℕ)))) := by
        refine Probability.avg_eq_of_const ?_
        intro x
        exact avg_avg_comm
          (fun a : LongCodeValue q => fun z : LongCodePoint q R =>
            fiberDiff x a z ^ (2 : ℕ))
    _ =
      Probability.avg (fun x : LongCodePoint q R =>
        Probability.avg (fun z : LongCodePoint q R =>
          longCodeCoordinateFiberVariance (q := q) (R := R) F i
            (longCodePrefixRevealPoint (q := q) (R := R) k x z))) := by
        refine Probability.avg_eq_of_const ?_
        intro x
        refine Probability.avg_eq_of_const ?_
        intro z
        exact hlocal x z
    _ =
      longCodeCoordinateVarianceAvg (q := q) (R := R) F i := by
        unfold longCodeCoordinateVarianceAvg
        exact avg_avg_longCodePrefixRevealPoint_eq_avg
          (q := q) (R := R) k
          (longCodeCoordinateFiberVariance (q := q) (R := R) F i)

/-- The degree cutoff `R` keeps every Fourier character on `R` coordinates. -/
theorem longCodeLowDegreePartC_card_eq
    {q R : ℕ} [NeZero q] (h : LongCodeComplexFunc q R)
    (x : LongCodePoint q R) :
    longCodeLowDegreePartC (q := q) (R := R) R h x = h x := by
  have hhigh :
      longCodeHighDegreePartC (q := q) (R := R) R h x = 0 := by
    unfold longCodeHighDegreePartC
    refine Finset.sum_eq_zero ?_
    intro α hα
    have hdeg : R < longCodeDegree (q := q) α := by
      exact (Finset.mem_filter.mp hα).2
    have hle : longCodeDegree (q := q) α ≤ R := by
      simpa [longCodeDegree] using
        (Finset.card_le_univ (s := longCodeSupport (q := q) α))
    exact (not_lt_of_ge hle hdeg).elim
  have hsplit :=
    longCodeLowDegreePartC_add_highDegreePartC
      (q := q) (R := R) R h x
  rw [hhigh, add_zero] at hsplit
  exact hsplit

/-- Full Fourier block using coordinate `i`. -/
def longCodeFullCoordBlockC
    {q R : ℕ} [NeZero q] (F : LongCodeRealFunc q R) (i : Fin R) :
    LongCodeComplexFunc q R :=
  longCodeLowDegreeCoordBlockC (q := q) (R := R) R i (longCodeComplexify F)

/-- Real part of the full Fourier block using coordinate `i`. -/
def longCodeFullCoordBlock
    {q R : ℕ} [NeZero q] (F : LongCodeRealFunc q R) (i : Fin R) :
    LongCodeRealFunc q R :=
  fun x => Complex.re (longCodeFullCoordBlockC (q := q) (R := R) F i x)

/-- Full Fourier block not using coordinate `i`. -/
def longCodeFullCoordFreePartC
    {q R : ℕ} [NeZero q] (F : LongCodeRealFunc q R) (i : Fin R) :
    LongCodeComplexFunc q R :=
  longCodeLowDegreeCoordFreePartC (q := q) (R := R) R i (longCodeComplexify F)

/-- Real part of the full Fourier block not using coordinate `i`. -/
def longCodeFullCoordFreePart
    {q R : ℕ} [NeZero q] (F : LongCodeRealFunc q R) (i : Fin R) :
    LongCodeRealFunc q R :=
  fun x => Complex.re (longCodeFullCoordFreePartC (q := q) (R := R) F i x)

/-- The full `i`-free and `i`-active Fourier blocks reconstruct the function. -/
theorem longCodeFullCoordFreePart_add_block
    {q R : ℕ} [NeZero q] (F : LongCodeRealFunc q R) (i : Fin R)
    (x : LongCodePoint q R) :
    longCodeFullCoordFreePart (q := q) (R := R) F i x +
        longCodeFullCoordBlock (q := q) (R := R) F i x =
      F x := by
  unfold longCodeFullCoordFreePart longCodeFullCoordBlock
    longCodeFullCoordFreePartC longCodeFullCoordBlockC
  rw [← Complex.add_re]
  rw [longCodeLowDegreeCoordFreePartC_add_block]
  rw [longCodeLowDegreePartC_card_eq]
  rfl

/-- The active full coordinate block has zero mean on each coordinate fiber. -/
theorem sum_longCodeFullCoordBlockC_update_eq_zero
    {q R : ℕ} [NeZero q] (F : LongCodeRealFunc q R) (i : Fin R)
    (x : LongCodePoint q R) :
    ∑ a : LongCodeValue q,
      longCodeFullCoordBlockC (q := q) (R := R) F i
        (Function.update x i a) = 0 := by
  unfold longCodeFullCoordBlockC longCodeLowDegreeCoordBlockC
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro α hα
  have hblock : α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ R := by
    exact (Finset.mem_filter.mp hα).2
  have hsumAvg :
      (((Fintype.card (LongCodeValue q) : ℂ)⁻¹) *
          ∑ a : LongCodeValue q,
            longCodeChar (q := q) α (Function.update x i a)) = 0 :=
    avg_longCodeChar_update_eq_zero_of_coord_ne_zero
      (q := q) (R := R) i hblock.1
  have hcard_ne : ((Fintype.card (LongCodeValue q) : ℂ)) ≠ 0 := by
    have hcard_nat : Fintype.card (LongCodeValue q) ≠ 0 := by
      simpa [LongCodeValue] using (NeZero.ne q)
    exact_mod_cast hcard_nat
  have hchar :
      ∑ a : LongCodeValue q,
        longCodeChar (q := q) α (Function.update x i a) = 0 := by
    apply mul_left_cancel₀ hcard_ne
    simpa [mul_assoc] using hsumAvg
  let c : ℂ :=
    longCodeFourierCoeff (q := q) (R := R) (longCodeComplexify F) α
  calc
    (∑ a : LongCodeValue q,
        longCodeFourierCoeff (q := q) (R := R) (longCodeComplexify F) α *
          longCodeChar (q := q) α (Function.update x i a))
        =
      ∑ a : LongCodeValue q,
        c * longCodeChar (q := q) α (Function.update x i a) := by
        rfl
    _ = c *
        ∑ a : LongCodeValue q,
          longCodeChar (q := q) α (Function.update x i a) := by
        rw [Finset.mul_sum]
    _ = 0 := by
        rw [hchar]
        simp [c]

/-- The real active full coordinate block has zero mean on each coordinate fiber. -/
theorem avg_longCodeFullCoordBlock_update_eq_zero
    {q R : ℕ} [NeZero q] (F : LongCodeRealFunc q R) (i : Fin R)
    (x : LongCodePoint q R) :
    Probability.avg (fun a : LongCodeValue q =>
      longCodeFullCoordBlock (q := q) (R := R) F i
        (Function.update x i a)) = 0 := by
  unfold Probability.avg longCodeFullCoordBlock
  have hsum :
      ∑ a : LongCodeValue q,
        longCodeFullCoordBlockC (q := q) (R := R) F i
          (Function.update x i a) = 0 :=
    sum_longCodeFullCoordBlockC_update_eq_zero
      (q := q) (R := R) F i x
  have hre :
      ∑ a : LongCodeValue q,
        Complex.re
          (longCodeFullCoordBlockC (q := q) (R := R) F i
            (Function.update x i a)) = 0 := by
    simpa using congrArg Complex.re hsum
  rw [hre]
  simp

/-- The full coordinate-free block is constant on coordinate fibers. -/
theorem longCodeFullCoordFreePart_update
    {q R : ℕ} [NeZero q] (F : LongCodeRealFunc q R) (i : Fin R)
    (x : LongCodePoint q R) (a : LongCodeValue q) :
    longCodeFullCoordFreePart (q := q) (R := R) F i
        (Function.update x i a)
      =
    longCodeFullCoordFreePart (q := q) (R := R) F i x := by
  unfold longCodeFullCoordFreePart longCodeFullCoordFreePartC
  rw [longCodeLowDegreeCoordFreePartC_eq_of_eq_off_coord]
  intro j hj
  simp [Function.update, hj]

/-- The coordinate-fiber mean is exactly the full coordinate-free Fourier part. -/
theorem avg_update_eq_longCodeFullCoordFreePart
    {q R : ℕ} [NeZero q] (F : LongCodeRealFunc q R) (i : Fin R)
    (x : LongCodePoint q R) :
    Probability.avg (fun a : LongCodeValue q => F (Function.update x i a))
      =
    longCodeFullCoordFreePart (q := q) (R := R) F i x := by
  have hdecomp :
      Probability.avg (fun a : LongCodeValue q => F (Function.update x i a))
        =
      Probability.avg (fun a : LongCodeValue q =>
        longCodeFullCoordFreePart (q := q) (R := R) F i
            (Function.update x i a) +
          longCodeFullCoordBlock (q := q) (R := R) F i
            (Function.update x i a)) := by
    refine Probability.avg_eq_of_const ?_
    intro a
    exact (longCodeFullCoordFreePart_add_block
      (q := q) (R := R) F i (Function.update x i a)).symm
  have hfree :
      Probability.avg (fun a : LongCodeValue q =>
        longCodeFullCoordFreePart (q := q) (R := R) F i
          (Function.update x i a))
        =
      longCodeFullCoordFreePart (q := q) (R := R) F i x := by
    calc
      Probability.avg (fun a : LongCodeValue q =>
          longCodeFullCoordFreePart (q := q) (R := R) F i
            (Function.update x i a))
          =
        Probability.avg (fun _a : LongCodeValue q =>
          longCodeFullCoordFreePart (q := q) (R := R) F i x) := by
          refine Probability.avg_eq_of_const (α := LongCodeValue q) ?_
          intro a
          exact longCodeFullCoordFreePart_update (q := q) (R := R) F i x a
      _ = longCodeFullCoordFreePart (q := q) (R := R) F i x :=
          avg_const (α := LongCodeValue q)
            (longCodeFullCoordFreePart (q := q) (R := R) F i x)
  have hblock :
      Probability.avg (fun a : LongCodeValue q =>
        longCodeFullCoordBlock (q := q) (R := R) F i
          (Function.update x i a)) = 0 :=
    avg_longCodeFullCoordBlock_update_eq_zero (q := q) (R := R) F i x
  have havg_add :
      Probability.avg (fun a : LongCodeValue q =>
        longCodeFullCoordFreePart (q := q) (R := R) F i
            (Function.update x i a) +
          longCodeFullCoordBlock (q := q) (R := R) F i
            (Function.update x i a))
        =
      Probability.avg (fun a : LongCodeValue q =>
        longCodeFullCoordFreePart (q := q) (R := R) F i
          (Function.update x i a)) +
      Probability.avg (fun a : LongCodeValue q =>
        longCodeFullCoordBlock (q := q) (R := R) F i
          (Function.update x i a)) := by
    unfold Probability.avg
    rw [Finset.sum_add_distrib]
    ring
  rw [hdecomp, havg_add, hfree, hblock]
  ring

/-- Coordinate fiber variance is the global `L²` mass of the active Fourier block. -/
theorem longCodeCoordinateVarianceAvg_eq_avg_sq_fullCoordBlock
    {q R : ℕ} [NeZero q] (F : LongCodeRealFunc q R) (i : Fin R) :
    longCodeCoordinateVarianceAvg (q := q) (R := R) F i
      =
    Probability.avg (fun x : LongCodePoint q R =>
      longCodeFullCoordBlock (q := q) (R := R) F i x ^ (2 : ℕ)) := by
  unfold longCodeCoordinateVarianceAvg longCodeCoordinateFiberVariance
  calc
    Probability.avg (fun x : LongCodePoint q R =>
        Probability.avg (fun a : LongCodeValue q =>
          (F (Function.update x i a) -
            Probability.avg (fun b : LongCodeValue q => F (Function.update x i b))) ^ (2 : ℕ)))
        =
      Probability.avg (fun x : LongCodePoint q R =>
        Probability.avg (fun a : LongCodeValue q =>
          longCodeFullCoordBlock (q := q) (R := R) F i
            (Function.update x i a) ^ (2 : ℕ))) := by
        refine Probability.avg_eq_of_const ?_
        intro x
        refine Probability.avg_eq_of_const ?_
        intro a
        have hmean := avg_update_eq_longCodeFullCoordFreePart
          (q := q) (R := R) F i x
        have hsplit := longCodeFullCoordFreePart_add_block
          (q := q) (R := R) F i (Function.update x i a)
        have hfree := longCodeFullCoordFreePart_update
          (q := q) (R := R) F i x a
        rw [hmean, ← hsplit, hfree]
        ring
    _ =
      Probability.avg (fun x : LongCodePoint q R =>
        longCodeFullCoordBlock (q := q) (R := R) F i x ^ (2 : ℕ)) := by
        exact avg_avg_update_eq_avg
          (q := q) (R := R) i
          (fun x : LongCodePoint q R =>
            longCodeFullCoordBlock (q := q) (R := R) F i x ^ (2 : ℕ))

/-- The real full coordinate block has `L²` mass bounded by full influence. -/
theorem avg_sq_longCodeFullCoordBlock_le_lowDegreeInfluence_card
    {q R : ℕ} [NeZero q] (F : LongCodeRealFunc q R) (i : Fin R) :
    Probability.avg (fun x : LongCodePoint q R =>
        longCodeFullCoordBlock (q := q) (R := R) F i x ^ (2 : ℕ))
      ≤
    longCodeLowDegreeInfluence (q := q) (R := R) R F i := by
  have hpoint :
      Probability.avg (fun x : LongCodePoint q R =>
          longCodeFullCoordBlock (q := q) (R := R) F i x ^ (2 : ℕ))
        ≤
      Probability.avg (fun x : LongCodePoint q R =>
        Complex.normSq (longCodeFullCoordBlockC (q := q) (R := R) F i x)) := by
    exact Slice.avg_le_avg_of_mono fun x _ => by
      unfold longCodeFullCoordBlock
      simpa [pow_two] using
        Complex.re_sq_le_normSq
          (longCodeFullCoordBlockC (q := q) (R := R) F i x)
  have hnorm :
      Probability.avg (fun x : LongCodePoint q R =>
        Complex.normSq (longCodeFullCoordBlockC (q := q) (R := R) F i x))
        =
      longCodeLowDegreeInfluence (q := q) (R := R) R F i := by
    have hnormC :
        (↑(Probability.avg (fun x : LongCodePoint q R =>
          Complex.normSq (longCodeFullCoordBlockC (q := q) (R := R) F i x))) : ℂ)
          =
        ↑(longCodeLowDegreeInfluence (q := q) (R := R) R F i) := by
      have hsumEq :
          ∑ x : LongCodePoint q R,
            (Complex.normSq
              (longCodeFullCoordBlockC (q := q) (R := R) F i x) : ℂ)
            =
          ∑ x : LongCodePoint q R,
            longCodeFullCoordBlockC (q := q) (R := R) F i x *
              conj (longCodeFullCoordBlockC (q := q) (R := R) F i x) := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        rw [Complex.normSq_eq_conj_mul_self]
        ring_nf
      calc
        (↑(Probability.avg (fun x : LongCodePoint q R =>
            Complex.normSq (longCodeFullCoordBlockC (q := q) (R := R) F i x))) : ℂ)
            =
          ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
            ∑ x : LongCodePoint q R,
              (Complex.normSq
                (longCodeFullCoordBlockC (q := q) (R := R) F i x) : ℂ) := by
            simp [Probability.avg, div_eq_mul_inv, mul_comm]
        _ =
          ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
            ∑ x : LongCodePoint q R,
              longCodeFullCoordBlockC (q := q) (R := R) F i x *
                conj (longCodeFullCoordBlockC (q := q) (R := R) F i x) := by
            rw [hsumEq]
        _ =
          ↑(longCodeLowDegreeInfluence (q := q) (R := R) R F i) := by
            exact longCodeLowDegreeCoordBlockC_l2_eq_real
              (q := q) (R := R) R i F
    exact Complex.ofReal_injective hnormC
  exact hpoint.trans (le_of_eq hnorm)

/-- Coordinate fiber variance is bounded by the full coordinate influence. -/
theorem longCodeCoordinateVarianceAvg_le_lowDegreeInfluence_card
    {q R : ℕ} [NeZero q] (F : LongCodeRealFunc q R) (i : Fin R) :
    longCodeCoordinateVarianceAvg (q := q) (R := R) F i
      ≤
    longCodeLowDegreeInfluence (q := q) (R := R) R F i := by
  rw [longCodeCoordinateVarianceAvg_eq_avg_sq_fullCoordBlock]
  exact avg_sq_longCodeFullCoordBlock_le_lowDegreeInfluence_card
    (q := q) (R := R) F i

/-- Doob variance gain is bounded by the full coordinate influence. -/
theorem longCodeDoobFiberVarianceUniformAvg_le_lowDegreeInfluence_card
    {q R : ℕ} [NeZero q] (k : ℕ) (hk : k < R)
    (F : LongCodeRealFunc q R) :
    Probability.avg (fun x : LongCodePoint q R =>
        longCodeDoobFiberVariance (q := q) (R := R) k hk F x)
      ≤
    longCodeLowDegreeInfluence (q := q) (R := R) R F ⟨k, hk⟩ :=
  (longCodeDoobFiberVarianceUniformAvg_le_coordinateVarianceAvg
    (q := q) (R := R) k hk F).trans
    (longCodeCoordinateVarianceAvg_le_lowDegreeInfluence_card
      (q := q) (R := R) F ⟨k, hk⟩)

/-- Linearity of the uniform finite average for the quadratic expansion shape. -/
theorem avg_sub_two_mul_add
    {α : Type*} [Fintype α] (f g h : α → ℝ) :
    Probability.avg (fun x : α => f x - 2 * g x + h x) =
      Probability.avg f - 2 * Probability.avg g + Probability.avg h := by
  unfold Probability.avg
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have htwo :
      (∑ x : α, 2 * g x) = 2 * ∑ x : α, g x := by
    rw [Finset.mul_sum]
  rw [htwo]
  ring

/-- Finite telescoping for successive differences. -/
theorem sum_range_successive_sub (S : ℕ → ℝ) (R : ℕ) :
    (Finset.range R).sum (fun k : ℕ => S (k + 1) - S k) = S R - S 0 := by
  induction R with
  | zero =>
      simp
  | succ R ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- Second moment of the `k`th long-code Doob reveal. -/
def longCodeDoobSquareMoment
    {q R : ℕ} [NeZero q] (k : ℕ)
    (F : LongCodeRealFunc q R) : ℝ :=
  Probability.avg (fun x : LongCodePoint q R =>
    longCodeDoobReveal (q := q) (R := R) k F x ^ (2 : ℕ))

/--
The uniform average of the `k`th fiber variance is the increment in the second
moment of the Doob reveal martingale.
-/
theorem longCodeDoobFiberVariance_avg_eq_squareMoment_sub
    {q R : ℕ} [NeZero q] (k : ℕ) (hk : k < R)
    (F : LongCodeRealFunc q R) :
    Probability.avg (fun x : LongCodePoint q R =>
        longCodeDoobFiberVariance (q := q) (R := R) k hk F x)
      =
    longCodeDoobSquareMoment (q := q) (R := R) (k + 1) F -
      longCodeDoobSquareMoment (q := q) (R := R) k F := by
  let Fk : LongCodeRealFunc q R :=
    longCodeDoobReveal (q := q) (R := R) k F
  let Fks : LongCodeRealFunc q R :=
    longCodeDoobReveal (q := q) (R := R) (k + 1) F
  have hmean :
      ∀ x : LongCodePoint q R,
        Probability.avg (fun a : LongCodeValue q =>
            Fks (Function.update x ⟨k, hk⟩ a)) = Fk x := by
    intro x
    simpa [Fk, Fks] using
      longCodeDoobReveal_succ_avg_update_eq
        (q := q) (R := R) k hk F x
  have hsq_update :
      Probability.avg (fun x : LongCodePoint q R =>
          Probability.avg (fun a : LongCodeValue q =>
            Fks (Function.update x ⟨k, hk⟩ a) ^ (2 : ℕ)))
        =
      Probability.avg (fun x : LongCodePoint q R => Fks x ^ (2 : ℕ)) := by
    exact avg_avg_update_eq_avg
      (q := q) (R := R) ⟨k, hk⟩
      (fun x : LongCodePoint q R => Fks x ^ (2 : ℕ))
  have hcross_inner :
      ∀ x : LongCodePoint q R,
        Probability.avg (fun a : LongCodeValue q =>
            Fks (Function.update x ⟨k, hk⟩ a) * Fk x)
          = Fk x ^ (2 : ℕ) := by
    intro x
    calc
      Probability.avg (fun a : LongCodeValue q =>
          Fks (Function.update x ⟨k, hk⟩ a) * Fk x)
          =
        Probability.avg (fun a : LongCodeValue q =>
          Fks (Function.update x ⟨k, hk⟩ a)) * Fk x := by
          simpa [mul_comm] using
            (Probability.avg_mul_const
              (f := fun a : LongCodeValue q =>
                Fks (Function.update x ⟨k, hk⟩ a))
              (c := Fk x)).symm
      _ = Fk x ^ (2 : ℕ) := by
          rw [hmean x]
          ring
  have hcross :
      Probability.avg (fun x : LongCodePoint q R =>
          Probability.avg (fun a : LongCodeValue q =>
            Fks (Function.update x ⟨k, hk⟩ a) * Fk x))
        =
      Probability.avg (fun x : LongCodePoint q R => Fk x ^ (2 : ℕ)) := by
    exact Probability.avg_eq_of_const hcross_inner
  have hbase_inner :
      ∀ x : LongCodePoint q R,
        Probability.avg (fun _a : LongCodeValue q => Fk x ^ (2 : ℕ)) =
          Fk x ^ (2 : ℕ) := by
    intro x
    simpa using
      (avg_const (α := LongCodeValue q) (c := Fk x ^ (2 : ℕ)))
  have hbase :
      Probability.avg (fun x : LongCodePoint q R =>
          Probability.avg (fun _a : LongCodeValue q => Fk x ^ (2 : ℕ)))
        =
      Probability.avg (fun x : LongCodePoint q R => Fk x ^ (2 : ℕ)) := by
    exact Probability.avg_eq_of_const hbase_inner
  have hinner_expand :
      ∀ x : LongCodePoint q R,
        Probability.avg (fun a : LongCodeValue q =>
          Fks (Function.update x ⟨k, hk⟩ a) ^ (2 : ℕ) -
            2 * (Fks (Function.update x ⟨k, hk⟩ a) * Fk x) +
              Fk x ^ (2 : ℕ))
          =
        Probability.avg (fun a : LongCodeValue q =>
          Fks (Function.update x ⟨k, hk⟩ a) ^ (2 : ℕ)) -
          2 * Probability.avg (fun a : LongCodeValue q =>
            Fks (Function.update x ⟨k, hk⟩ a) * Fk x) +
          Probability.avg (fun _a : LongCodeValue q => Fk x ^ (2 : ℕ)) := by
    intro x
    exact avg_sub_two_mul_add
      (fun a : LongCodeValue q =>
        Fks (Function.update x ⟨k, hk⟩ a) ^ (2 : ℕ))
      (fun a : LongCodeValue q =>
        Fks (Function.update x ⟨k, hk⟩ a) * Fk x)
      (fun _a : LongCodeValue q => Fk x ^ (2 : ℕ))
  calc
    Probability.avg (fun x : LongCodePoint q R =>
        longCodeDoobFiberVariance (q := q) (R := R) k hk F x)
        =
      Probability.avg (fun x : LongCodePoint q R =>
        Probability.avg (fun a : LongCodeValue q =>
          (Fks (Function.update x ⟨k, hk⟩ a) - Fk x) ^ (2 : ℕ))) := by
        rfl
    _ =
      Probability.avg (fun x : LongCodePoint q R =>
        Probability.avg (fun a : LongCodeValue q =>
          Fks (Function.update x ⟨k, hk⟩ a) ^ (2 : ℕ) -
            2 * (Fks (Function.update x ⟨k, hk⟩ a) * Fk x) +
              Fk x ^ (2 : ℕ))) := by
        refine Probability.avg_eq_of_const ?_
        intro x
        refine Probability.avg_eq_of_const ?_
        intro a
        ring
    _ =
      Probability.avg (fun x : LongCodePoint q R =>
          Probability.avg (fun a : LongCodeValue q =>
            Fks (Function.update x ⟨k, hk⟩ a) ^ (2 : ℕ)) -
            2 * Probability.avg (fun a : LongCodeValue q =>
              Fks (Function.update x ⟨k, hk⟩ a) * Fk x) +
              Probability.avg (fun _a : LongCodeValue q => Fk x ^ (2 : ℕ))) := by
        exact Probability.avg_eq_of_const hinner_expand
    _ =
      Probability.avg (fun x : LongCodePoint q R =>
        Probability.avg (fun a : LongCodeValue q =>
          Fks (Function.update x ⟨k, hk⟩ a) ^ (2 : ℕ))) -
        2 *
          Probability.avg (fun x : LongCodePoint q R =>
            Probability.avg (fun a : LongCodeValue q =>
              Fks (Function.update x ⟨k, hk⟩ a) * Fk x)) +
        Probability.avg (fun x : LongCodePoint q R =>
          Probability.avg (fun _a : LongCodeValue q => Fk x ^ (2 : ℕ))) := by
        exact avg_sub_two_mul_add
          (fun x : LongCodePoint q R =>
            Probability.avg (fun a : LongCodeValue q =>
              Fks (Function.update x ⟨k, hk⟩ a) ^ (2 : ℕ)))
          (fun x : LongCodePoint q R =>
            Probability.avg (fun a : LongCodeValue q =>
              Fks (Function.update x ⟨k, hk⟩ a) * Fk x))
          (fun x : LongCodePoint q R =>
            Probability.avg (fun _a : LongCodeValue q => Fk x ^ (2 : ℕ)))
    _ =
      longCodeDoobSquareMoment (q := q) (R := R) (k + 1) F -
        longCodeDoobSquareMoment (q := q) (R := R) k F := by
        rw [hsq_update, hcross, hbase]
        simp [longCodeDoobSquareMoment, Fk, Fks]
        ring

/-- Pair-space left variance averages are ordinary uniform fiber-variance averages. -/
theorem longCodeDoobLeftFiberVarianceAvg_eq_uniform
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (hk : k < R) (F : LongCodeRealFunc q R) :
    longCodeDoobLeftFiberVarianceAvg
        (q := q) (R := R) ρ hρ k hk F
      =
    Probability.avg (fun x : LongCodePoint q R =>
      longCodeDoobFiberVariance (q := q) (R := R) k hk F x) := by
  change
    (longCodeNoisePairMass (q := q) (R := R) ρ hρ).avg
      (longCodeDoobLeftFiberVarianceOnPair (q := q) (R := R) k hk F) =
    Probability.avg (fun x : LongCodePoint q R =>
      longCodeDoobFiberVariance (q := q) (R := R) k hk F x)
  have hfun :
      longCodeDoobLeftFiberVarianceOnPair (q := q) (R := R) k hk F =
        fun xy : LongCodePoint q R × LongCodePoint q R =>
          longCodeDoobFiberVariance (q := q) (R := R) k hk F xy.1 := by
    funext xy
    rfl
  rw [hfun]
  simpa [FiniteProbabilityMass.leftAvg, longCodeMean] using
    longCodeNoisePairMass_leftAvg_eq_mean
      (q := q) (R := R) hρ
      (fun x : LongCodePoint q R =>
        longCodeDoobFiberVariance (q := q) (R := R) k hk F x)

/-- Pair-space right variance averages are ordinary uniform fiber-variance averages. -/
theorem longCodeDoobRightFiberVarianceAvg_eq_uniform
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (hk : k < R) (G : LongCodeRealFunc q R) :
    longCodeDoobRightFiberVarianceAvg
        (q := q) (R := R) ρ hρ k hk G
      =
    Probability.avg (fun y : LongCodePoint q R =>
      longCodeDoobFiberVariance (q := q) (R := R) k hk G y) := by
  change
    (longCodeNoisePairMass (q := q) (R := R) ρ hρ).avg
      (longCodeDoobRightFiberVarianceOnPair (q := q) (R := R) k hk G) =
    Probability.avg (fun y : LongCodePoint q R =>
      longCodeDoobFiberVariance (q := q) (R := R) k hk G y)
  have hfun :
      longCodeDoobRightFiberVarianceOnPair (q := q) (R := R) k hk G =
        fun xy : LongCodePoint q R × LongCodePoint q R =>
          longCodeDoobFiberVariance (q := q) (R := R) k hk G xy.2 := by
    funext xy
    rfl
  rw [hfun]
  simpa [FiniteProbabilityMass.rightAvg, longCodeMean] using
    longCodeNoisePairMass_rightAvg_eq_mean
      (q := q) (R := R) hρ
      (fun y : LongCodePoint q R =>
        longCodeDoobFiberVariance (q := q) (R := R) k hk G y)

/-- Left pair-space variance average as a Doob square-moment increment. -/
theorem longCodeDoobLeftFiberVarianceAvg_eq_squareMoment_sub
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (hk : k < R) (F : LongCodeRealFunc q R) :
    longCodeDoobLeftFiberVarianceAvg
        (q := q) (R := R) ρ hρ k hk F
      =
    longCodeDoobSquareMoment (q := q) (R := R) (k + 1) F -
      longCodeDoobSquareMoment (q := q) (R := R) k F := by
  rw [longCodeDoobLeftFiberVarianceAvg_eq_uniform]
  exact longCodeDoobFiberVariance_avg_eq_squareMoment_sub
    (q := q) (R := R) k hk F

/-- Right pair-space variance average as a Doob square-moment increment. -/
theorem longCodeDoobRightFiberVarianceAvg_eq_squareMoment_sub
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (hk : k < R) (G : LongCodeRealFunc q R) :
    longCodeDoobRightFiberVarianceAvg
        (q := q) (R := R) ρ hρ k hk G
      =
    longCodeDoobSquareMoment (q := q) (R := R) (k + 1) G -
      longCodeDoobSquareMoment (q := q) (R := R) k G := by
  rw [longCodeDoobRightFiberVarianceAvg_eq_uniform]
  exact longCodeDoobFiberVariance_avg_eq_squareMoment_sub
    (q := q) (R := R) k hk G

/-- Uniform averaged Doob fiber variance, totalized outside `k < R` by zero. -/
def longCodeDoobFiberVarianceUniformAvgOfNat
    {q R : ℕ} [NeZero q] (F : LongCodeRealFunc q R) (k : ℕ) : ℝ :=
  if hk : k < R then
    Probability.avg (fun x : LongCodePoint q R =>
      longCodeDoobFiberVariance (q := q) (R := R) k hk F x)
  else 0

/-- Left pair-space averaged Doob fiber variance, totalized outside `k < R` by zero. -/
def longCodeDoobLeftFiberVarianceAvgOfNat
    {q R : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (F : LongCodeRealFunc q R) (k : ℕ) : ℝ :=
  if hk : k < R then
    longCodeDoobLeftFiberVarianceAvg
      (q := q) (R := R) ρ hρ k hk F
  else 0

/-- Right pair-space averaged Doob fiber variance, totalized outside `k < R` by zero. -/
def longCodeDoobRightFiberVarianceAvgOfNat
    {q R : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (G : LongCodeRealFunc q R) (k : ℕ) : ℝ :=
  if hk : k < R then
    longCodeDoobRightFiberVarianceAvg
      (q := q) (R := R) ρ hρ k hk G
  else 0

/-- The total averaged fiber variance of the Doob reveal chain is the variance of `F`. -/
theorem sum_longCodeDoobFiberVarianceUniformAvgOfNat_eq_variance
    {q R : ℕ} [NeZero q] (F : LongCodeRealFunc q R) :
    (Finset.range R).sum
        (longCodeDoobFiberVarianceUniformAvgOfNat
          (q := q) (R := R) F)
      =
    longCodeVariance F := by
  let S : ℕ → ℝ :=
    fun k : ℕ => longCodeDoobSquareMoment (q := q) (R := R) k F
  have hterms :
      (Finset.range R).sum
          (longCodeDoobFiberVarianceUniformAvgOfNat
            (q := q) (R := R) F)
        =
      (Finset.range R).sum (fun k : ℕ => S (k + 1) - S k) := by
    refine Finset.sum_congr rfl ?_
    intro k hk_mem
    have hk : k < R := by
      simpa using hk_mem
    simp [longCodeDoobFiberVarianceUniformAvgOfNat, hk, S,
      longCodeDoobFiberVariance_avg_eq_squareMoment_sub (q := q) (R := R) k hk F]
  have hR :
      S R = Probability.avg (fun x : LongCodePoint q R => F x ^ (2 : ℕ)) := by
    simp [S, longCodeDoobSquareMoment]
  have h0 :
      S 0 = (Probability.avg F) ^ (2 : ℕ) := by
    change
      Probability.avg (fun _x : LongCodePoint q R => (Probability.avg F) ^ (2 : ℕ)) =
        (Probability.avg F) ^ (2 : ℕ)
    simpa using
      (avg_const
        (α := LongCodePoint q R) (c := (Probability.avg F) ^ (2 : ℕ)))
  calc
    (Finset.range R).sum
        (longCodeDoobFiberVarianceUniformAvgOfNat
          (q := q) (R := R) F)
        =
      (Finset.range R).sum (fun k : ℕ => S (k + 1) - S k) := hterms
    _ = S R - S 0 := sum_range_successive_sub S R
    _ = longCodeVariance F := by
        rw [hR, h0]
        rfl

/-- The left pair-space Doob variance profile has total mass `Var(F)`. -/
theorem sum_longCodeDoobLeftFiberVarianceAvgOfNat_eq_variance
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (F : LongCodeRealFunc q R) :
    (Finset.range R).sum
        (longCodeDoobLeftFiberVarianceAvgOfNat
          (q := q) (R := R) ρ hρ F)
      =
    longCodeVariance F := by
  calc
    (Finset.range R).sum
        (longCodeDoobLeftFiberVarianceAvgOfNat
          (q := q) (R := R) ρ hρ F)
        =
      (Finset.range R).sum
        (longCodeDoobFiberVarianceUniformAvgOfNat
          (q := q) (R := R) F) := by
        refine Finset.sum_congr rfl ?_
        intro k hk_mem
        have hk : k < R := by
          simpa using hk_mem
        simp [longCodeDoobLeftFiberVarianceAvgOfNat,
          longCodeDoobFiberVarianceUniformAvgOfNat, hk,
          longCodeDoobLeftFiberVarianceAvg_eq_uniform (q := q) (R := R) hρ k hk F]
    _ = longCodeVariance F :=
        sum_longCodeDoobFiberVarianceUniformAvgOfNat_eq_variance
          (q := q) (R := R) F

/-- The left Doob variance profile has total mass at most one for `[0,1]` functions. -/
theorem sum_longCodeDoobLeftFiberVarianceAvgOfNat_le_one_of_unitInterval
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (F : LongCodeRealFunc q R)
    (hF0 : ∀ x : LongCodePoint q R, 0 ≤ F x)
    (hF1 : ∀ x : LongCodePoint q R, F x ≤ 1) :
    (Finset.range R).sum
        (longCodeDoobLeftFiberVarianceAvgOfNat
          (q := q) (R := R) ρ hρ F)
      ≤ 1 := by
  rw [sum_longCodeDoobLeftFiberVarianceAvgOfNat_eq_variance
    (q := q) (R := R) hρ F]
  exact longCodeVariance_le_one_of_unitInterval
    (q := q) (R := R) hF0 hF1

/-- The right pair-space Doob variance profile has total mass `Var(G)`. -/
theorem sum_longCodeDoobRightFiberVarianceAvgOfNat_eq_variance
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (G : LongCodeRealFunc q R) :
    (Finset.range R).sum
        (longCodeDoobRightFiberVarianceAvgOfNat
          (q := q) (R := R) ρ hρ G)
      =
    longCodeVariance G := by
  calc
    (Finset.range R).sum
        (longCodeDoobRightFiberVarianceAvgOfNat
          (q := q) (R := R) ρ hρ G)
        =
      (Finset.range R).sum
        (longCodeDoobFiberVarianceUniformAvgOfNat
          (q := q) (R := R) G) := by
        refine Finset.sum_congr rfl ?_
        intro k hk_mem
        have hk : k < R := by
          simpa using hk_mem
        simp [longCodeDoobRightFiberVarianceAvgOfNat,
          longCodeDoobFiberVarianceUniformAvgOfNat, hk,
          longCodeDoobRightFiberVarianceAvg_eq_uniform (q := q) (R := R) hρ k hk G]
    _ = longCodeVariance G :=
        sum_longCodeDoobFiberVarianceUniformAvgOfNat_eq_variance
          (q := q) (R := R) G

/-- The right Doob variance profile has total mass at most one for `[0,1]` functions. -/
theorem sum_longCodeDoobRightFiberVarianceAvgOfNat_le_one_of_unitInterval
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (G : LongCodeRealFunc q R)
    (hG0 : ∀ x : LongCodePoint q R, 0 ≤ G x)
    (hG1 : ∀ x : LongCodePoint q R, G x ≤ 1) :
    (Finset.range R).sum
        (longCodeDoobRightFiberVarianceAvgOfNat
          (q := q) (R := R) ρ hρ G)
      ≤ 1 := by
  rw [sum_longCodeDoobRightFiberVarianceAvgOfNat_eq_variance
    (q := q) (R := R) hρ G]
  exact longCodeVariance_le_one_of_unitInterval
    (q := q) (R := R) hG0 hG1

/-- Left totalized Doob variance profiles are nonnegative on their support. -/
theorem longCodeDoobLeftFiberVarianceAvgOfNat_nonneg
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (F : LongCodeRealFunc q R) :
    ∀ k : ℕ, k < R →
      0 ≤ longCodeDoobLeftFiberVarianceAvgOfNat
        (q := q) (R := R) ρ hρ F k := by
  intro k hk
  have hnonneg :
      0 ≤ longCodeDoobLeftFiberVarianceAvg
        (q := q) (R := R) ρ hρ k hk F := by
    rw [longCodeDoobLeftFiberVarianceAvg_eq_uniform
      (q := q) (R := R) hρ k hk F]
    exact Probability.avg_nonneg fun x : LongCodePoint q R =>
      Probability.avg_nonneg fun a : LongCodeValue q =>
        sq_nonneg
          (longCodeDoobFiberIncrement (q := q) (R := R) k hk F x a)
  simpa [longCodeDoobLeftFiberVarianceAvgOfNat, hk] using hnonneg

/-- Right totalized Doob variance profiles are nonnegative on their support. -/
theorem longCodeDoobRightFiberVarianceAvgOfNat_nonneg
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (G : LongCodeRealFunc q R) :
    ∀ k : ℕ, k < R →
      0 ≤ longCodeDoobRightFiberVarianceAvgOfNat
        (q := q) (R := R) ρ hρ G k := by
  intro k hk
  have hnonneg :
      0 ≤ longCodeDoobRightFiberVarianceAvg
        (q := q) (R := R) ρ hρ k hk G := by
    rw [longCodeDoobRightFiberVarianceAvg_eq_uniform
      (q := q) (R := R) hρ k hk G]
    exact Probability.avg_nonneg fun y : LongCodePoint q R =>
      Probability.avg_nonneg fun a : LongCodeValue q =>
        sq_nonneg
          (longCodeDoobFiberIncrement (q := q) (R := R) k hk G y a)
  simpa [longCodeDoobRightFiberVarianceAvgOfNat, hk] using hnonneg

/-- Left Doob variance profile of a smoothed endpoint is bounded by weighted influence. -/
theorem longCodeDoobLeftFiberVarianceAvgOfNat_noise_le_weightedInfluence
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (lam : ℝ) (f : LongCodeRealFunc q R) :
    ∀ k : ℕ, ∀ hk : k < R,
      longCodeDoobLeftFiberVarianceAvgOfNat
          (q := q) (R := R) ρ hρ
          (longCodeNoise (q := q) (R := R) lam f) k
        ≤
      longCodeWeightedInfluence (q := q) (R := R) (lam ^ (2 : ℕ)) f ⟨k, hk⟩ := by
  intro k hk
  calc
    longCodeDoobLeftFiberVarianceAvgOfNat
        (q := q) (R := R) ρ hρ
        (longCodeNoise (q := q) (R := R) lam f) k
        =
      Probability.avg (fun x : LongCodePoint q R =>
        longCodeDoobFiberVariance (q := q) (R := R) k hk
          (longCodeNoise (q := q) (R := R) lam f) x) := by
        simp [longCodeDoobLeftFiberVarianceAvgOfNat, hk,
          longCodeDoobLeftFiberVarianceAvg_eq_uniform
            (q := q) (R := R) hρ k hk
            (longCodeNoise (q := q) (R := R) lam f)]
    _ ≤
      longCodeLowDegreeInfluence (q := q) (R := R) R
        (longCodeNoise (q := q) (R := R) lam f) ⟨k, hk⟩ :=
        longCodeDoobFiberVarianceUniformAvg_le_lowDegreeInfluence_card
          (q := q) (R := R) k hk
          (longCodeNoise (q := q) (R := R) lam f)
    _ =
      longCodeWeightedInfluence (q := q) (R := R) (lam ^ (2 : ℕ)) f ⟨k, hk⟩ :=
        longCodeLowDegreeInfluence_card_noise_eq_weightedInfluence
          (q := q) (R := R) lam f ⟨k, hk⟩

/-- Right Doob variance profile of a smoothed endpoint is bounded by weighted influence. -/
theorem longCodeDoobRightFiberVarianceAvgOfNat_noise_le_weightedInfluence
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (lam : ℝ) (g : LongCodeRealFunc q R) :
    ∀ k : ℕ, ∀ hk : k < R,
      longCodeDoobRightFiberVarianceAvgOfNat
          (q := q) (R := R) ρ hρ
          (longCodeNoise (q := q) (R := R) lam g) k
        ≤
      longCodeWeightedInfluence (q := q) (R := R) (lam ^ (2 : ℕ)) g ⟨k, hk⟩ := by
  intro k hk
  calc
    longCodeDoobRightFiberVarianceAvgOfNat
        (q := q) (R := R) ρ hρ
        (longCodeNoise (q := q) (R := R) lam g) k
        =
      Probability.avg (fun y : LongCodePoint q R =>
        longCodeDoobFiberVariance (q := q) (R := R) k hk
          (longCodeNoise (q := q) (R := R) lam g) y) := by
        simp [longCodeDoobRightFiberVarianceAvgOfNat, hk,
          longCodeDoobRightFiberVarianceAvg_eq_uniform
            (q := q) (R := R) hρ k hk
            (longCodeNoise (q := q) (R := R) lam g)]
    _ ≤
      longCodeLowDegreeInfluence (q := q) (R := R) R
        (longCodeNoise (q := q) (R := R) lam g) ⟨k, hk⟩ :=
        longCodeDoobFiberVarianceUniformAvg_le_lowDegreeInfluence_card
          (q := q) (R := R) k hk
          (longCodeNoise (q := q) (R := R) lam g)
    _ =
      longCodeWeightedInfluence (q := q) (R := R) (lam ^ (2 : ℕ)) g ⟨k, hk⟩ :=
        longCodeLowDegreeInfluence_card_noise_eq_weightedInfluence
          (q := q) (R := R) lam g ⟨k, hk⟩

/-- Fourth moment of the left Doob increment over the correlated pair space. -/
def longCodeDoobLeftFiberIncrementFourthMoment
    {q R : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (hk : k < R) (F : LongCodeRealFunc q R) : ℝ :=
  (longCodeNoisePairMass (q := q) (R := R) ρ hρ).avg
    (fun xy : LongCodePoint q R × LongCodePoint q R =>
      Probability.avg (fun a : LongCodeValue q =>
        |longCodeDoobFiberIncrement (q := q) (R := R) k hk F xy.1 a| ^ (4 : ℕ)))

/-- Fourth moment of the right Doob increment over the correlated pair space. -/
def longCodeDoobRightFiberIncrementFourthMoment
    {q R : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (hk : k < R) (G : LongCodeRealFunc q R) : ℝ :=
  (longCodeNoisePairMass (q := q) (R := R) ρ hρ).avg
    (fun xy : LongCodePoint q R × LongCodePoint q R =>
      Probability.avg (fun a : LongCodeValue q =>
        |longCodeDoobFiberIncrement (q := q) (R := R) k hk G xy.2 a| ^ (4 : ℕ)))

/--
The `L²` norm of the left conditional-variance profile is bounded by the
fourth moment of the underlying Doob increment.
-/
theorem longCodeDoobLeftFiberVarianceSecondMoment_le_incrementFourthMoment
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (hk : k < R) (F : LongCodeRealFunc q R) :
    longCodeDoobLeftFiberVarianceSecondMoment
        (q := q) (R := R) ρ hρ k hk F
      ≤
    longCodeDoobLeftFiberIncrementFourthMoment
        (q := q) (R := R) ρ hρ k hk F := by
  let prob := longCodeNoisePairMass (q := q) (R := R) ρ hρ
  let inc : LongCodePoint q R × LongCodePoint q R → LongCodeValue q → ℝ :=
    fun xy a => longCodeDoobFiberIncrement (q := q) (R := R) k hk F xy.1 a
  have hpoint :
      ∀ xy : LongCodePoint q R × LongCodePoint q R,
        (Probability.avg (fun a : LongCodeValue q => inc xy a ^ (2 : ℕ))) ^ (2 : ℕ)
          ≤
        Probability.avg (fun a : LongCodeValue q => |inc xy a| ^ (4 : ℕ)) := by
    intro xy
    calc
      (Probability.avg (fun a : LongCodeValue q => inc xy a ^ (2 : ℕ))) ^ (2 : ℕ)
          ≤
        Probability.avg (fun a : LongCodeValue q =>
          (inc xy a ^ (2 : ℕ)) ^ (2 : ℕ)) :=
          sq_avg_le_avg_sq (fun a : LongCodeValue q => inc xy a ^ (2 : ℕ))
      _ =
        Probability.avg (fun a : LongCodeValue q => |inc xy a| ^ (4 : ℕ)) := by
          refine Probability.avg_eq_of_const ?_
          intro a
          have hsq : |inc xy a| ^ (2 : ℕ) = inc xy a ^ (2 : ℕ) :=
            sq_abs (inc xy a)
          rw [← hsq]
          ring
  unfold longCodeDoobLeftFiberVarianceSecondMoment
    longCodeDoobLeftFiberIncrementFourthMoment
    longCodeDoobLeftFiberVarianceOnPair
  exact prob.avg_le_of_pointwise hpoint

/--
The `L²` norm of the right conditional-variance profile is bounded by the
fourth moment of the underlying Doob increment.
-/
theorem longCodeDoobRightFiberVarianceSecondMoment_le_incrementFourthMoment
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (hk : k < R) (G : LongCodeRealFunc q R) :
    longCodeDoobRightFiberVarianceSecondMoment
        (q := q) (R := R) ρ hρ k hk G
      ≤
    longCodeDoobRightFiberIncrementFourthMoment
        (q := q) (R := R) ρ hρ k hk G := by
  let prob := longCodeNoisePairMass (q := q) (R := R) ρ hρ
  let inc : LongCodePoint q R × LongCodePoint q R → LongCodeValue q → ℝ :=
    fun xy a => longCodeDoobFiberIncrement (q := q) (R := R) k hk G xy.2 a
  have hpoint :
      ∀ xy : LongCodePoint q R × LongCodePoint q R,
        (Probability.avg (fun a : LongCodeValue q => inc xy a ^ (2 : ℕ))) ^ (2 : ℕ)
          ≤
        Probability.avg (fun a : LongCodeValue q => |inc xy a| ^ (4 : ℕ)) := by
    intro xy
    calc
      (Probability.avg (fun a : LongCodeValue q => inc xy a ^ (2 : ℕ))) ^ (2 : ℕ)
          ≤
        Probability.avg (fun a : LongCodeValue q =>
          (inc xy a ^ (2 : ℕ)) ^ (2 : ℕ)) :=
          sq_avg_le_avg_sq (fun a : LongCodeValue q => inc xy a ^ (2 : ℕ))
      _ =
        Probability.avg (fun a : LongCodeValue q => |inc xy a| ^ (4 : ℕ)) := by
          refine Probability.avg_eq_of_const ?_
          intro a
          have hsq : |inc xy a| ^ (2 : ℕ) = inc xy a ^ (2 : ℕ) :=
            sq_abs (inc xy a)
          rw [← hsq]
          ring
  unfold longCodeDoobRightFiberVarianceSecondMoment
    longCodeDoobRightFiberIncrementFourthMoment
    longCodeDoobRightFiberVarianceOnPair
  exact prob.avg_le_of_pointwise hpoint

/--
Concrete low-degree/tail-profile context for the actual Doob martingale
variance profiles.

The only coordinatewise inputs left explicit are the real mathematical ones:
domination of the Doob variance gain by the full smoothed coordinate
influence.  The total variance budget is supplied by the Doob martingale
identity proved above.
-/
theorem lowDegreeTailProfileContext_of_doobVarianceProfiles_smoothedNoCommon_transport
    {q R : ℕ} [NeZero q] {rhoWeight rhoPair τ Rtail : ℝ}
    (hrhoWeight0 : 0 ≤ rhoWeight) (hrhoWeight1 : rhoWeight ≤ 1)
    (hrhoPair : 0 ≤ rhoPair ∧ rhoPair ≤ 1)
    (d : ℕ) (π : Equiv.Perm (Fin R))
    (f g F G : LongCodeRealFunc q R)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∀ x, F x ≤ 1)
    (hG0 : ∀ x, 0 ≤ G x) (hG1 : ∀ x, G x ≤ 1)
    (hτ_nonneg : 0 ≤ τ)
    (hα_dom :
      ∀ k, ∀ hk : k < R,
        longCodeDoobLeftFiberVarianceAvgOfNat
            (q := q) (R := R) rhoPair hrhoPair F k
          ≤ longCodeWeightedInfluence
              (q := q) (R := R) rhoWeight f ⟨k, hk⟩)
    (hβ_dom :
      ∀ k, ∀ hk : k < R,
        longCodeDoobRightFiberVarianceAvgOfNat
            (q := q) (R := R) rhoPair hrhoPair G k
          ≤ longCodeWeightedInfluence
              (q := q) (R := R) rhoWeight
              (longCodePermuteRealFunc (q := q) (R := R) π g) ⟨k, hk⟩)
    (hno :
      ∀ i : Fin R,
        min
          (longCodeLowDegreeInfluence (q := q) (R := R) d f i)
          (longCodeLowDegreeInfluence (q := q) (R := R) d g (π i))
            ≤ τ)
    (htail_budget :
      2 * longCodeDegreeTailBudget rhoWeight d R ≤ Rtail) :
    LowDegreeTailProfileContext R
      (longCodeDoobLeftFiberVarianceAvgOfNat
        (q := q) (R := R) rhoPair hrhoPair F)
      (longCodeDoobRightFiberVarianceAvgOfNat
        (q := q) (R := R) rhoPair hrhoPair G)
      (longCodeLowDegreeInfluenceProfile (q := q) (R := R) d f)
      (longCodeLowDegreeInfluenceProfile (q := q) (R := R) d
        (longCodePermuteRealFunc (q := q) (R := R) π g))
      (longCodeHighDegreeTailProfileNat (q := q) (R := R) rhoWeight d f)
      (longCodeHighDegreeTailProfileNat (q := q) (R := R) rhoWeight d
        (longCodePermuteRealFunc (q := q) (R := R) π g))
      τ Rtail := by
  exact
    lowDegreeTailProfileContext_of_smoothedLongCodeNoCommon_transport
      (q := q) (R := R) (ρ := rhoWeight) (τ := τ)
      (Rtail := Rtail)
      hrhoWeight0 hrhoWeight1 d π f g
      (longCodeDoobLeftFiberVarianceAvgOfNat
        (q := q) (R := R) rhoPair hrhoPair F)
      (longCodeDoobRightFiberVarianceAvgOfNat
        (q := q) (R := R) rhoPair hrhoPair G)
      hf0 hf1 hg0 hg1 hτ_nonneg
      (longCodeDoobLeftFiberVarianceAvgOfNat_nonneg
        (q := q) (R := R) hrhoPair F)
      (longCodeDoobRightFiberVarianceAvgOfNat_nonneg
        (q := q) (R := R) hrhoPair G)
      (sum_longCodeDoobLeftFiberVarianceAvgOfNat_le_one_of_unitInterval
        (q := q) (R := R) hrhoPair F hF0 hF1)
      (sum_longCodeDoobRightFiberVarianceAvgOfNat_le_one_of_unitInterval
        (q := q) (R := R) hrhoPair G hG0 hG1)
      hα_dom hβ_dom hno htail_budget

/--
Concrete Doob fiber-error sum controlled by the no-common low-degree influence
and the Rao high-degree tail profile, using the actual martingale variance
profiles.

This removes the abstract `LowDegreeTailProfileContext` and variance-sum
hypotheses from the caller.  The remaining assumptions are the substantive
analytic inputs still to be proved for the long-code reveal step: domination of
the Doob variance gains by full smoothed influences and the conditional
`L²/L¹` variance-profile bound.
-/
theorem longCodeDoobFiberErrorSum_le_smoothedNoCommonTailProfileBudget_of_varianceSecondMoment
    {q R : ℕ} [NeZero q] {rhoWeight rhoPair C H τ Rtail : ℝ}
    (hrhoWeight0 : 0 ≤ rhoWeight) (hrhoWeight1 : rhoWeight ≤ 1)
    (hrhoPair : 0 ≤ rhoPair ∧ rhoPair ≤ 1)
    (d : ℕ) (π : Equiv.Perm (Fin R))
    (f g F G : LongCodeRealFunc q R)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∀ x, F x ≤ 1)
    (hG0 : ∀ x, 0 ≤ G x) (hG1 : ∀ x, G x ≤ 1)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hτ_nonneg : 0 ≤ τ)
    (hα_dom :
      ∀ k, ∀ hk : k < R,
        longCodeDoobLeftFiberVarianceAvgOfNat
            (q := q) (R := R) rhoPair hrhoPair F k
          ≤ longCodeWeightedInfluence
              (q := q) (R := R) rhoWeight f ⟨k, hk⟩)
    (hβ_dom :
      ∀ k, ∀ hk : k < R,
        longCodeDoobRightFiberVarianceAvgOfNat
            (q := q) (R := R) rhoPair hrhoPair G k
          ≤ longCodeWeightedInfluence
              (q := q) (R := R) rhoWeight
              (longCodePermuteRealFunc (q := q) (R := R) π g) ⟨k, hk⟩)
    (hα_l2 :
      ∀ k : ℕ, ∀ hk : k < R,
        longCodeDoobLeftFiberVarianceSecondMoment
          (q := q) (R := R) rhoPair hrhoPair k hk F ≤
            H *
              (longCodeDoobLeftFiberVarianceAvgOfNat
                (q := q) (R := R) rhoPair hrhoPair F k) ^ (2 : ℕ))
    (hβ_l2 :
      ∀ k : ℕ, ∀ hk : k < R,
        longCodeDoobRightFiberVarianceSecondMoment
          (q := q) (R := R) rhoPair hrhoPair k hk G ≤
            H *
              (longCodeDoobRightFiberVarianceAvgOfNat
                (q := q) (R := R) rhoPair hrhoPair G k) ^ (2 : ℕ))
    (hno :
      ∀ i : Fin R,
        min
          (longCodeLowDegreeInfluence (q := q) (R := R) d f i)
          (longCodeLowDegreeInfluence (q := q) (R := R) d g (π i))
            ≤ τ)
    (htail_budget :
      2 * longCodeDegreeTailBudget rhoWeight d R ≤ Rtail) :
    longCodeDoobFiberErrorSum
        (q := q) (R := R) rhoPair hrhoPair C F G
      ≤
    (C * (2 * Real.sqrt H)) *
      (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) := by
  let α : ℕ → ℝ :=
    longCodeDoobLeftFiberVarianceAvgOfNat
      (q := q) (R := R) rhoPair hrhoPair F
  let β : ℕ → ℝ :=
    longCodeDoobRightFiberVarianceAvgOfNat
      (q := q) (R := R) rhoPair hrhoPair G
  have hprofile :
      LowDegreeTailProfileContext R α β
        (longCodeLowDegreeInfluenceProfile (q := q) (R := R) d f)
        (longCodeLowDegreeInfluenceProfile (q := q) (R := R) d
          (longCodePermuteRealFunc (q := q) (R := R) π g))
        (longCodeHighDegreeTailProfileNat (q := q) (R := R) rhoWeight d f)
        (longCodeHighDegreeTailProfileNat (q := q) (R := R) rhoWeight d
          (longCodePermuteRealFunc (q := q) (R := R) π g))
        τ Rtail := by
    dsimp [α, β]
    exact
      lowDegreeTailProfileContext_of_doobVarianceProfiles_smoothedNoCommon_transport
        (q := q) (R := R)
        (rhoWeight := rhoWeight) (rhoPair := rhoPair)
        (τ := τ) (Rtail := Rtail)
        hrhoWeight0 hrhoWeight1 hrhoPair d π f g F G
        hf0 hf1 hg0 hg1 hF0 hF1 hG0 hG1 hτ_nonneg
        hα_dom hβ_dom hno htail_budget
  exact
    longCodeDoobFiberErrorSum_le_lowDegreeTailProfileBudget_of_varianceSecondMoment
      (q := q) (R := R) (ρ := rhoPair) (C := C)
      (H := H) (τ := τ) (Rtail := Rtail)
      (hρ := hrhoPair) (F := F) (G := G)
      (α := α) (β := β)
      hC hH hprofile
      (by
        intro k hk
        simp [α, longCodeDoobLeftFiberVarianceAvgOfNat, hk])
      (by
        intro k hk
        simp [β, longCodeDoobRightFiberVarianceAvgOfNat, hk])
      (by
        intro k hk
        simpa [α] using hα_l2 k hk)
      (by
        intro k hk
        simpa [β] using hβ_l2 k hk)

/--
Concrete Doob fiber-error sum for the actual smoothed transported endpoints.

This discharges the coordinatewise variance-domination inputs in the previous
theorem using the Fourier martingale/influence comparison proved above:
revealing coordinate `k` in `T_lam f` or `T_lam (g ∘ π)` has variance at most
the corresponding weighted influence with weight `lam^2`.  The only remaining
coordinatewise analytic input is the uniform `L²/L¹` control of the conditional
variance profile.
-/
theorem longCodeDoobFiberErrorSum_le_smoothedNoCommonTailProfileBudget_of_smoothedNoise_varianceSecondMoment
    {q R : ℕ} [NeZero q] {rhoPair C H τ Rtail lam : ℝ}
    (hrhoPair : 0 ≤ rhoPair ∧ rhoPair ≤ 1)
    (hlam : 0 ≤ lam ∧ lam ≤ 1)
    (d : ℕ) (π : Equiv.Perm (Fin R))
    (f g : LongCodeRealFunc q R)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hτ_nonneg : 0 ≤ τ)
    (hα_l2 :
      ∀ k : ℕ, ∀ hk : k < R,
        longCodeDoobLeftFiberVarianceSecondMoment
          (q := q) (R := R) rhoPair hrhoPair k hk
          (longCodeNoise (q := q) (R := R) lam f) ≤
            H *
              (longCodeDoobLeftFiberVarianceAvgOfNat
                (q := q) (R := R) rhoPair hrhoPair
                (longCodeNoise (q := q) (R := R) lam f) k) ^ (2 : ℕ))
    (hβ_l2 :
      ∀ k : ℕ, ∀ hk : k < R,
        longCodeDoobRightFiberVarianceSecondMoment
          (q := q) (R := R) rhoPair hrhoPair k hk
          (longCodeNoise (q := q) (R := R) lam
            (longCodePermuteRealFunc (q := q) (R := R) π g)) ≤
            H *
              (longCodeDoobRightFiberVarianceAvgOfNat
                (q := q) (R := R) rhoPair hrhoPair
                (longCodeNoise (q := q) (R := R) lam
                  (longCodePermuteRealFunc (q := q) (R := R) π g)) k) ^ (2 : ℕ))
    (hno :
      ∀ i : Fin R,
        min
          (longCodeLowDegreeInfluence (q := q) (R := R) d f i)
          (longCodeLowDegreeInfluence (q := q) (R := R) d g (π i))
            ≤ τ)
    (htail_budget :
      2 * longCodeDegreeTailBudget (lam ^ (2 : ℕ)) d R ≤ Rtail) :
    longCodeDoobFiberErrorSum
        (q := q) (R := R) rhoPair hrhoPair C
        (longCodeNoise (q := q) (R := R) lam f)
        (longCodeNoise (q := q) (R := R) lam
          (longCodePermuteRealFunc (q := q) (R := R) π g))
      ≤
    (C * (2 * Real.sqrt H)) *
      (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) := by
  let gπ : LongCodeRealFunc q R :=
    longCodePermuteRealFunc (q := q) (R := R) π g
  have hweight0 : 0 ≤ lam ^ (2 : ℕ) := by
    simpa [pow_two] using sq_nonneg lam
  have hweight1 : lam ^ (2 : ℕ) ≤ 1 := by
    have hmul : lam * lam ≤ 1 * 1 := by
      exact mul_le_mul hlam.2 hlam.2 hlam.1 (by norm_num)
    simpa [pow_two] using hmul
  have hgπ0 : ∀ x : LongCodePoint q R, 0 ≤ gπ x := by
    simpa [gπ] using
      longCodePermuteRealFunc_nonneg (q := q) (R := R) π g hg0
  have hgπ1 : ∀ x : LongCodePoint q R, gπ x ≤ 1 := by
    simpa [gπ] using
      longCodePermuteRealFunc_le_one (q := q) (R := R) π g hg1
  have hF0 :
      ∀ x : LongCodePoint q R,
        0 ≤ longCodeNoise (q := q) (R := R) lam f x := by
    intro x
    exact (longCodeNoise_mem_unitInterval_of_unitInterval
      (q := q) (R := R) hlam.1 hlam.2 hf0 hf1 x).1
  have hF1 :
      ∀ x : LongCodePoint q R,
        longCodeNoise (q := q) (R := R) lam f x ≤ 1 := by
    intro x
    exact (longCodeNoise_mem_unitInterval_of_unitInterval
      (q := q) (R := R) hlam.1 hlam.2 hf0 hf1 x).2
  have hG0 :
      ∀ x : LongCodePoint q R,
        0 ≤ longCodeNoise (q := q) (R := R) lam gπ x := by
    intro x
    exact (longCodeNoise_mem_unitInterval_of_unitInterval
      (q := q) (R := R) hlam.1 hlam.2 hgπ0 hgπ1 x).1
  have hG1 :
      ∀ x : LongCodePoint q R,
        longCodeNoise (q := q) (R := R) lam gπ x ≤ 1 := by
    intro x
    exact (longCodeNoise_mem_unitInterval_of_unitInterval
      (q := q) (R := R) hlam.1 hlam.2 hgπ0 hgπ1 x).2
  exact
    longCodeDoobFiberErrorSum_le_smoothedNoCommonTailProfileBudget_of_varianceSecondMoment
      (q := q) (R := R)
      (rhoWeight := lam ^ (2 : ℕ)) (rhoPair := rhoPair)
      (C := C) (H := H) (τ := τ) (Rtail := Rtail)
      hweight0 hweight1 hrhoPair d π f g
      (longCodeNoise (q := q) (R := R) lam f)
      (longCodeNoise (q := q) (R := R) lam gπ)
      hf0 hf1 hg0 hg1 hF0 hF1 hG0 hG1 hC hH hτ_nonneg
      (longCodeDoobLeftFiberVarianceAvgOfNat_noise_le_weightedInfluence
        (q := q) (R := R) hrhoPair lam f)
      (by
        dsimp [gπ]
        exact longCodeDoobRightFiberVarianceAvgOfNat_noise_le_weightedInfluence
          (q := q) (R := R) hrhoPair lam
          (longCodePermuteRealFunc (q := q) (R := R) π g))
      (by
        intro k hk
        exact hα_l2 k hk)
      (by
        intro k hk
        simpa [gπ] using hβ_l2 k hk)
      hno htail_budget

/--
Concrete smoothed transported Doob fiber-error bound with paper-facing fourth
moment hypotheses on the actual Doob increments.

The fourth-moment assumptions imply the variance-profile `L²/L¹` hypotheses by
Jensen on each coordinate fiber, so this is the form closest to the Doob
tail-profile route.
-/
theorem longCodeDoobFiberErrorSum_le_smoothedNoCommonTailProfileBudget_of_smoothedNoise_incrementFourthMoment
    {q R : ℕ} [NeZero q] {rhoPair C H τ Rtail lam : ℝ}
    (hrhoPair : 0 ≤ rhoPair ∧ rhoPair ≤ 1)
    (hlam : 0 ≤ lam ∧ lam ≤ 1)
    (d : ℕ) (π : Equiv.Perm (Fin R))
    (f g : LongCodeRealFunc q R)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hτ_nonneg : 0 ≤ τ)
    (hα_fourth :
      ∀ k : ℕ, ∀ hk : k < R,
        longCodeDoobLeftFiberIncrementFourthMoment
          (q := q) (R := R) rhoPair hrhoPair k hk
          (longCodeNoise (q := q) (R := R) lam f) ≤
            H *
              (longCodeDoobLeftFiberVarianceAvgOfNat
                (q := q) (R := R) rhoPair hrhoPair
                (longCodeNoise (q := q) (R := R) lam f) k) ^ (2 : ℕ))
    (hβ_fourth :
      ∀ k : ℕ, ∀ hk : k < R,
        longCodeDoobRightFiberIncrementFourthMoment
          (q := q) (R := R) rhoPair hrhoPair k hk
          (longCodeNoise (q := q) (R := R) lam
            (longCodePermuteRealFunc (q := q) (R := R) π g)) ≤
            H *
              (longCodeDoobRightFiberVarianceAvgOfNat
                (q := q) (R := R) rhoPair hrhoPair
                (longCodeNoise (q := q) (R := R) lam
                  (longCodePermuteRealFunc (q := q) (R := R) π g)) k) ^ (2 : ℕ))
    (hno :
      ∀ i : Fin R,
        min
          (longCodeLowDegreeInfluence (q := q) (R := R) d f i)
          (longCodeLowDegreeInfluence (q := q) (R := R) d g (π i))
            ≤ τ)
    (htail_budget :
      2 * longCodeDegreeTailBudget (lam ^ (2 : ℕ)) d R ≤ Rtail) :
    longCodeDoobFiberErrorSum
        (q := q) (R := R) rhoPair hrhoPair C
        (longCodeNoise (q := q) (R := R) lam f)
        (longCodeNoise (q := q) (R := R) lam
          (longCodePermuteRealFunc (q := q) (R := R) π g))
      ≤
    (C * (2 * Real.sqrt H)) *
      (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) := by
  refine
    longCodeDoobFiberErrorSum_le_smoothedNoCommonTailProfileBudget_of_smoothedNoise_varianceSecondMoment
      (q := q) (R := R) (rhoPair := rhoPair) (C := C) (H := H)
      (τ := τ) (Rtail := Rtail) (lam := lam)
      hrhoPair hlam d π f g hf0 hf1 hg0 hg1 hC hH hτ_nonneg ?_ ?_
      hno htail_budget
  · intro k hk
    exact
      (longCodeDoobLeftFiberVarianceSecondMoment_le_incrementFourthMoment
        (q := q) (R := R) hrhoPair k hk
        (longCodeNoise (q := q) (R := R) lam f)).trans
        (hα_fourth k hk)
  · intro k hk
    exact
      (longCodeDoobRightFiberVarianceSecondMoment_le_incrementFourthMoment
        (q := q) (R := R) hrhoPair k hk
        (longCodeNoise (q := q) (R := R) lam
          (longCodePermuteRealFunc (q := q) (R := R) π g))).trans
        (hβ_fourth k hk)

/--
Smoothed transported product bound with the concrete no-common/tail-profile
Doob error estimate inserted.

This is the direct §5-§7 pipeline output: the only remaining analytic inputs
are the local regularized-Borell one-coordinate replacement step and the
uniform fourth-moment bounds for the actual smoothed Doob increments.
-/
theorem longCodeInner_le_borellJ_means_add_of_smoothedDoobFiberReplacement_noCommonTail_incrementFourthMoment
    {q R : ℕ} [NeZero q]
    {rho rhoPrime lam δ C H τ Rtail ε : ℝ}
    (hrho : rho = rhoPrime * lam ^ (2 : ℕ))
    (hrhoPrime : 0 ≤ rhoPrime ∧ rhoPrime ≤ 1)
    (hrhoPrimeMem : 0 < rhoPrime ∧ rhoPrime < 1)
    (hlam : 0 ≤ lam ∧ lam ≤ 1)
    (hδ : 0 ≤ δ ∧ δ ≤ 1 / 2)
    (d : ℕ) (π : Equiv.Perm (Fin R))
    (f g : LongCodeRealFunc q R)
    (hf0 : ∀ x : LongCodePoint q R, 0 ≤ f x)
    (hf1 : ∀ x : LongCodePoint q R, f x ≤ 1)
    (hg0 : ∀ x : LongCodePoint q R, 0 ≤ g x)
    (hg1 : ∀ x : LongCodePoint q R, g x ≤ 1)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hτ_nonneg : 0 ≤ τ)
    (hfiber :
      LongCodeDoobFiberReplacementStep rhoPrime δ C hrhoPrime
        (longCodeNoise (q := q) (R := R) lam f)
        (longCodeNoise (q := q) (R := R) lam
          (longCodePermuteRealFunc (q := q) (R := R) π g)))
    (hα_fourth :
      ∀ k : ℕ, ∀ hk : k < R,
        longCodeDoobLeftFiberIncrementFourthMoment
          (q := q) (R := R) rhoPrime hrhoPrime k hk
          (longCodeNoise (q := q) (R := R) lam f) ≤
            H *
              (longCodeDoobLeftFiberVarianceAvgOfNat
                (q := q) (R := R) rhoPrime hrhoPrime
                (longCodeNoise (q := q) (R := R) lam f) k) ^ (2 : ℕ))
    (hβ_fourth :
      ∀ k : ℕ, ∀ hk : k < R,
        longCodeDoobRightFiberIncrementFourthMoment
          (q := q) (R := R) rhoPrime hrhoPrime k hk
          (longCodeNoise (q := q) (R := R) lam
            (longCodePermuteRealFunc (q := q) (R := R) π g)) ≤
            H *
              (longCodeDoobRightFiberVarianceAvgOfNat
                (q := q) (R := R) rhoPrime hrhoPrime
                (longCodeNoise (q := q) (R := R) lam
                  (longCodePermuteRealFunc (q := q) (R := R) π g)) k) ^ (2 : ℕ))
    (hno :
      ∀ i : Fin R,
        min
          (longCodeLowDegreeInfluence (q := q) (R := R) d f i)
          (longCodeLowDegreeInfluence (q := q) (R := R) d g (π i))
            ≤ τ)
    (htail_budget :
      2 * longCodeDegreeTailBudget (lam ^ (2 : ℕ)) d R ≤ Rtail)
    (hmod :
      ∀ x' y',
        (0 ≤ x' ∧ x' ≤ 1) →
        (0 ≤ y' ∧ y' ≤ 1) →
        |x' - longCodeMean f| ≤ δ →
        |y' - longCodeMean g| ≤ δ →
        |borellJ x' y' rhoPrime -
            borellJ (longCodeMean f) (longCodeMean g) rhoPrime| ≤ ε) :
    longCodeInner (q := q) (R := R) f
        (longCodeNoise (q := q) (R := R) rho
          (longCodePermuteRealFunc (q := q) (R := R) π g))
      ≤
    borellJ (longCodeMean f) (longCodeMean g) rhoPrime +
      (C * (2 * Real.sqrt H)) *
        (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) +
      (3 * δ + ε) := by
  have hmain :=
    longCodeInner_le_borellJ_means_add_of_smoothedDoobFiberReplacement
      (q := q) (R := R) (rho := rho) (rhoPrime := rhoPrime)
      (lam := lam) (δ := δ) (C := C) (ε := ε)
      hrho hrhoPrime hrhoPrimeMem hlam hδ π f g
      hf0 hf1 hg0 hg1 hfiber hmod
  have hsum :
      longCodeDoobFiberErrorSum (q := q) (R := R) rhoPrime hrhoPrime C
        (longCodeNoise (q := q) (R := R) lam f)
        (longCodeNoise (q := q) (R := R) lam
          (longCodePermuteRealFunc (q := q) (R := R) π g))
        ≤
      (C * (2 * Real.sqrt H)) *
        (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) :=
    longCodeDoobFiberErrorSum_le_smoothedNoCommonTailProfileBudget_of_smoothedNoise_incrementFourthMoment
      (q := q) (R := R) (rhoPair := rhoPrime) (C := C) (H := H)
      (τ := τ) (Rtail := Rtail) (lam := lam)
      hrhoPrime hlam d π f g hf0 hf1 hg0 hg1 hC hH hτ_nonneg
      hα_fourth hβ_fourth hno htail_budget
  linarith

end

end UniqueGames.ConstantRegime
