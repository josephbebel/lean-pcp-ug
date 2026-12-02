import UniqueGames.ConstantRegime.RealChain.NoisyJoin.Local
import UniqueGames.ConstantRegime.RealChain.Gaussian.Resampling
import UniqueGames.ConstantRegime.RealChain.Gaussian.TailReduction
import UniqueGames.ConstantRegime.RealChain.Basis.Finiteness
import UniqueGames.LongCodeMOO.Gaussian.LinearIntegrable
import UniqueGames.LongCodeMOO.Coordinates.Join23

/-!
# UniqueGames.ConstantRegime.RealChain.NoisyJoin.Reduction

First global reduction for the noisy join proof.

This file turns the full average over cube points into an average over an active value and a tail
point, then applies the local reconstructed-function cubic bound pointwise in the Gaussian
variables.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

lemma integrable_of_integrable_rpow_threeHalves
    {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] [IsFiniteMeasure μ]
    (f : α → ℝ)
    (hf_meas : AEStronglyMeasurable f μ)
    (hint : Integrable (fun x => |f x| ^ (3 / 2 : ℝ)) μ) :
    Integrable f μ := by
  have hnorm :
      Integrable (fun x => ‖f x‖ ^ (3 / 2 : ℝ)) μ := by
    simpa [Real.norm_eq_abs] using hint
  have hpow :=
    MeasureTheory.integrable_norm_rpow_of_le
      (μ := μ)
      (f := f)
      hf_meas
      (p := (1 : ℝ)) (q := (3 / 2 : ℝ))
      (by positivity) (by positivity) (by norm_num)
      hnorm
  have hnorm₁ : Integrable (fun x => ‖f x‖) μ := by
    simpa using hpow
  exact (MeasureTheory.integrable_norm_iff hf_meas).mp hnorm₁

lemma abs_pow_three_rpow_twoThird
    (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (3 : ℕ)) ^ (2 / 3 : ℝ) = x ^ (2 : ℕ) := by
  have h3 : (x ^ (3 : ℕ) : ℝ) = x ^ (3 : ℝ) := by
    simp
  have h2 : x ^ (2 : ℝ) = (x ^ (2 : ℕ) : ℝ) := by
    simp
  calc
    (x ^ (3 : ℕ)) ^ (2 / 3 : ℝ) = (x ^ (3 : ℝ)) ^ (2 / 3 : ℝ) := by
      rw [h3]
    _ = x ^ ((3 : ℝ) * (2 / 3 : ℝ)) := by
      rw [Real.rpow_mul hx]
    _ = x ^ (2 : ℝ) := by congr 1; norm_num
    _ = x ^ (2 : ℕ) := by rw [h2]

lemma abs_pow_two_rpow_threeHalves
    (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (2 : ℕ)) ^ (3 / 2 : ℝ) = x ^ (3 : ℕ) := by
  have h2 : (x ^ (2 : ℕ) : ℝ) = x ^ (2 : ℝ) := by
    simp
  have h3 : x ^ (3 : ℝ) = (x ^ (3 : ℕ) : ℝ) := by
    simp
  calc
    (x ^ (2 : ℕ)) ^ (3 / 2 : ℝ) = (x ^ (2 : ℝ)) ^ (3 / 2 : ℝ) := by
      rw [h2]
    _ = x ^ ((2 : ℝ) * (3 / 2 : ℝ)) := by
      rw [Real.rpow_mul hx]
    _ = x ^ (3 : ℝ) := by congr 1; norm_num
    _ = x ^ (3 : ℕ) := by rw [h3]

lemma complex_ofReal_mul_tailScale_cancel
    {η : ℝ} (hη : η ≠ 0) (u v : ℂ) (d : ℕ) :
    (((η : ℝ) : ℂ) * (u * (v * ((((η ^ d : ℝ) : ℂ)) * (((η : ℝ) : ℂ)⁻¹))))
      ) =
    u * (v * (((η ^ d : ℝ) : ℂ))) := by
  have hηC : (((η : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast hη
  have hmul : (((η : ℝ) : ℂ) * (((η : ℝ) : ℂ)⁻¹)) = 1 := by
    exact mul_inv_cancel₀ hηC
  calc
    (((η : ℝ) : ℂ) * (u * (v * ((((η ^ d : ℝ) : ℂ)) * (((η : ℝ) : ℂ)⁻¹)))))
        =
      u * (v * ((((η ^ d : ℝ) : ℂ)) * ((((η : ℝ) : ℂ) * (((η : ℝ) : ℂ)⁻¹))))) := by
          ring
    _ = u * (v * ((((η ^ d : ℝ) : ℂ)) * 1)) := by
          rw [hmul]
    _ = u * (v * (((η ^ d : ℝ) : ℂ))) := by simp

lemma measurable_uncurry_noisyTailUnscaledSq
    {q R : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (xt : LongCodePoint q R) :
    Measurable
      (Function.uncurry
        (fun (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ)
            (yt : Fin (longCodePaperRealGaussianDim q R) → ℝ) =>
          let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
            yt ((longCodePaperRealGaussianEquiv q R)
              (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
          let y :=
            longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
              (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
              yr
          |Complex.re
            (∑ b : LongCodeValue q,
              longCodePaperRealActiveUnscaled (q := q) η
                  (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt) b *
                longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y)|
            ^ (2 : ℕ))) := by
  let x0 : LongCodePoint q (R + 1) := longCodePointInsertAt (q := q) k 0 xt
  let c' : LongCodePoint q (R + 1) → ℂ := fun α =>
    if α k = 0 then c α else (((η⁻¹ : ℝ) : ℂ) * c α)
  let F : (Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) → ℂ := fun y =>
    longCodePaperRealChainBasisSumC (q := q) (R := R + 1) s (k.1 + 1)
      (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c' β)) x0 y
  have hF_meas : Measurable F := by
    classical
    unfold F
    exact
      Finset.measurable_sum _ (fun β _ =>
        measurable_const.mul
          (measurable_longCodePaperRealChainBasisC
            (q := q) (R := R + 1) (k.1 + 1) β x0))
  have hcomp :
      Measurable
        (fun w =>
          Complex.re
            (F (longCodePaperRealTailSplitMeasurableEquiv (q := q) (R := R) k w))) := by
    exact Complex.continuous_re.measurable.comp
      (hF_meas.comp
        (longCodePaperRealTailSplitMeasurableEquiv (q := q) (R := R) k).measurable)
  convert hcomp.pow_const 2 using 1
  ext w
  rcases w with ⟨yk, yt⟩
  let A :=
    longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt
  let y :=
    longCodePaperRealTailSplitMeasurableEquiv (q := q) (R := R) k (yk, yt)
  have hsum :
      F y
        =
      ∑ b : LongCodeValue q,
          longCodePaperRealActiveUnscaled (q := q) η A b *
          longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y := by
    have hcoeff :
        ∀ b : LongCodeValue q,
          longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c' xt yt b
            =
          longCodePaperRealActiveUnscaled (q := q) η A b := by
      intro b
      rw [longCodePaperRealActiveUnscaled_noisyTailCoeff_apply
        (q := q) (R := R) hη k s c xt yt b]
      by_cases hb0 : b = 0
      · subst hb0
        simp [c', longCodePaperRealChainNoisyTailCoeffC]
      · simp only [c', hb0, longCodePaperRealChainNoisyTailCoeffC]
        refine Finset.sum_congr rfl ?_
        intro x hx
        by_cases hmem : longCodePointInsertAt (q := q) k b x ∈ s
        · simpa [hb0, hmem, mul_assoc, mul_left_comm, mul_comm] using
            (complex_ofReal_mul_tailScale_cancel (η := η) hη
              (longCodePaperRealChainBasisC (q := q) (R := R) k.1 x xt yt)
              (c (longCodePointInsertAt (q := q) k b x))
              (longCodeDegree (q := q) x))
        · simp [hmem]
    calc
      F y
          =
        ∑ b : LongCodeValue q,
          longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c' xt yt b *
          longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y := by
              simpa [F, c', x0, y, longCodePaperRealTailSplitMeasurableEquiv_apply,
                longCodePointTailGaussian_splitAssemble_eq (q := q) (R := R) k yk yt,
                longCodePaperRealGaussianFactor_insertAt_zero_eq_const] using
                (longCodePaperRealChainNoisyBasisSumC_succ_eq_sum_tailCoeff_mul_activeGaussian
                  (q := q) (R := R) η k s c' x0 y)
      _ =
        ∑ b : LongCodeValue q,
          longCodePaperRealActiveUnscaled (q := q) η A b *
            longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y := by
              refine Finset.sum_congr rfl ?_
              intro b hb
              rw [hcoeff b]
  simpa [Function.uncurry, y, longCodePaperRealTailSplitMeasurableEquiv_apply] using
    congrArg (fun z : ℂ => |Complex.re z| ^ (2 : ℕ)) hsum.symm

lemma integrable_active_noisyTailUnscaledCube
    {q R : ℕ} [NeZero q] {η : ℝ}
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (xt : LongCodePoint q R)
    (yt : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    Integrable
      (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
        let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
          yt ((longCodePaperRealGaussianEquiv q R)
            (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
        let y :=
          longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
            (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
            yr
        |Complex.re
          (∑ b : LongCodeValue q,
            longCodePaperRealActiveUnscaled (q := q) η
                (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt) b *
              longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y)|
          ^ (3 : ℕ))
      (Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)) := by
  let A :=
    longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt
  have hAsymm : ∀ b, A (-b) = Complex.conj (A b) := by
    intro b
    simpa [A] using
      longCodePaperRealChainNoisyTailCoeffC_neg_eq_conj
        (q := q) (R := R) η k s hs c hc xt yt b
  have hcongr :
      (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
        let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
          yt ((longCodePaperRealGaussianEquiv q R)
            (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
        let y :=
          longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
            (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
            yr
        |Complex.re
          (∑ b : LongCodeValue q,
            longCodePaperRealActiveUnscaled (q := q) η A b *
              longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y)|
          ^ (3 : ℕ))
        =
      (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
        |longCodePaperRealGaussianAffineCombo (q := q)
          (longCodePaperRealActiveBase (q := q) A)
          (longCodePaperRealActiveScaledCoeff (q := q) η A)
          (fun j => yk j)| ^ (3 : ℕ)) := by
    funext yk
    let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
      yt ((longCodePaperRealGaussianEquiv q R)
        (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
    let y :=
      longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
        (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
        yr
    have hre :
        Complex.re
          (∑ b : LongCodeValue q,
            longCodePaperRealActiveUnscaled (q := q) η A b *
              longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y)
          =
        longCodePaperRealGaussianAffineCombo (q := q)
          (longCodePaperRealActiveBase (q := q) A)
          (longCodePaperRealActiveScaledCoeff (q := q) η A)
          (fun j => yk j) := by
      calc
        Complex.re
            (∑ b : LongCodeValue q,
              longCodePaperRealActiveUnscaled (q := q) η A b *
                longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y)
            =
          longCodePaperRealGaussianAffineCombo (q := q)
            (longCodePaperRealActiveBase (q := q) A)
            (longCodePaperRealActiveScaledCoeff (q := q) η A)
            (longCodePaperRealActiveSlice (q := q) (R := R + 1) k y) := by
              simpa [A] using
                re_sum_mul_longCodePaperRealGaussianFactor_eq_scaledAffine
                  (q := q) (R := R + 1) η A k y
        _ =
          longCodePaperRealGaussianAffineCombo (q := q)
            (longCodePaperRealActiveBase (q := q) A)
            (longCodePaperRealActiveScaledCoeff (q := q) η A)
            (fun j => yk j) := by
              have hvec :
                  longCodePaperRealActiveVec (q := q)
                    (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
                    =
                  fun j => yk j := by
                funext j
                let j0 : Fin (localPaperRealActiveGaussianDim q) := j
                exact congrArg yk
                  ((localPaperRealActiveGaussianEquiv q).apply_symm_apply j0)
              rw [longCodePaperRealActiveSlice_splitAssemble
                (q := q) (R := R + 1) k
                (fun u => yk ((localPaperRealActiveGaussianEquiv q) u)) yr]
              exact congrArg
                (longCodePaperRealGaussianAffineCombo (q := q)
                  (longCodePaperRealActiveBase (q := q) A)
                  (longCodePaperRealActiveScaledCoeff (q := q) η A))
                hvec
    simpa [yr, y] using congrArg (fun t : ℝ => |t| ^ (3 : ℕ)) hre
  rw [hcongr]
  change
    Integrable
      (fun yk : Fin (localPaperRealActiveGaussianDim q) → ℝ =>
        |longCodePaperRealGaussianAffineCombo (q := q)
          (longCodePaperRealActiveBase (q := q) A)
          (longCodePaperRealActiveScaledCoeff (q := q) η A) yk| ^ (3 : ℕ))
      (Gaussian.gaussianPi (localPaperRealActiveGaussianDim q))
  simpa [A] using
    integrable_abs_longCodePaperRealGaussianAffineCombo_pow_three
      (q := q)
      (longCodePaperRealActiveBase (q := q) A)
      (longCodePaperRealActiveScaledCoeff (q := q) η A)

lemma integrable_uncurry_noisyTailUnscaledCube
    {q R : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (xt : LongCodePoint q R) :
    Integrable
      (Function.uncurry
        (fun (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ)
            (yt : Fin (longCodePaperRealGaussianDim q R) → ℝ) =>
          let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
            yt ((longCodePaperRealGaussianEquiv q R)
              (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
          let y :=
            longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
              (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
              yr
          |Complex.re
            (∑ b : LongCodeValue q,
              longCodePaperRealActiveUnscaled (q := q) η
                  (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt) b *
                longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y)|
            ^ (3 : ℕ)))
      ((Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)).prod
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R))) := by
  let x0 : LongCodePoint q (R + 1) := longCodePointInsertAt (q := q) k 0 xt
  let c' : LongCodePoint q (R + 1) → ℂ := fun α =>
    if α k = 0 then c α else (((η⁻¹ : ℝ) : ℂ) * c α)
  let F :
      (Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) → ℝ := fun y =>
    Complex.abs
      (longCodePaperRealChainBasisSumC (q := q) (R := R + 1) s (k.1 + 1)
        (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c' β)) x0 y) ^ (3 : ℕ)
  have hF_int : Integrable F (Gaussian.gaussianPi (longCodePaperRealGaussianDim q (R + 1))) := by
    simpa [F, c', x0] using
      integrable_abs_cube_longCodePaperRealChainNoisyBasisSumC
        (q := q) (R := R + 1) η s (k.1 + 1) c' x0
  have hcomp :=
    (longCodePaperRealTailSplitMeasurableEquiv_measurePreserving
      (q := q) (R := R) k).integrable_comp_of_integrable hF_int
  refine hcomp.congr ?_
  filter_upwards with w
  rcases w with ⟨yk, yt⟩
  let A :=
    longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt
  let y := longCodePaperRealTailSplitMeasurableEquiv (q := q) (R := R) k (yk, yt)
  have hAsymm : ∀ b, A (-b) = Complex.conj (A b) := by
    intro b
    simpa [A] using
      longCodePaperRealChainNoisyTailCoeffC_neg_eq_conj
        (q := q) (R := R) η k s hs c hc xt yt b
  have hAsymm' :
      ∀ b,
        longCodePaperRealActiveUnscaled (q := q) η A (-b)
          =
        Complex.conj (longCodePaperRealActiveUnscaled (q := q) η A b) := by
    intro b
    by_cases hb0 : b = 0
    · subst hb0
      simpa [longCodePaperRealActiveUnscaled] using hAsymm 0
    · have hneg0 : -b ≠ 0 := by
        simpa using hb0
      simp [longCodePaperRealActiveUnscaled, hb0, hneg0, hAsymm b, Complex.conj_mul,
        Complex.conj_ofReal, mul_comm]
  have hsum :
      F y
        =
      |Complex.re
        (∑ b : LongCodeValue q,
            longCodePaperRealActiveUnscaled (q := q) η A b *
              longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y)| ^ (3 : ℕ) := by
    have hcoeff :
        ∀ b : LongCodeValue q,
          longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c' xt yt b
            =
          longCodePaperRealActiveUnscaled (q := q) η A b := by
      intro b
      rw [longCodePaperRealActiveUnscaled_noisyTailCoeff_apply
        (q := q) (R := R) hη k s c xt yt b]
      by_cases hb0 : b = 0
      · subst hb0
        simp [c', longCodePaperRealChainNoisyTailCoeffC]
      · simp only [c', hb0, longCodePaperRealChainNoisyTailCoeffC]
        refine Finset.sum_congr rfl ?_
        intro x hx
        by_cases hmem : longCodePointInsertAt (q := q) k b x ∈ s
        · simpa [hb0, hmem, mul_assoc, mul_left_comm, mul_comm] using
            (complex_ofReal_mul_tailScale_cancel (η := η) hη
              (longCodePaperRealChainBasisC (q := q) (R := R) k.1 x xt yt)
              (c (longCodePointInsertAt (q := q) k b x))
              (longCodeDegree (q := q) x))
        · simp [hmem]
    have hfull :
        longCodePaperRealChainBasisSumC (q := q) (R := R + 1) s (k.1 + 1)
          (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c' β)) x0 y
          =
        ∑ b : LongCodeValue q,
          longCodePaperRealActiveUnscaled (q := q) η A b *
            longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y := by
      calc
        longCodePaperRealChainBasisSumC (q := q) (R := R + 1) s (k.1 + 1)
            (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c' β)) x0 y
            =
          ∑ b : LongCodeValue q,
            longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c' xt yt b *
              longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y := by
                simpa [x0, c', y, longCodePaperRealTailSplitMeasurableEquiv_apply,
                  longCodePointTailGaussian_splitAssemble_eq (q := q) (R := R) k yk yt,
                  longCodePaperRealGaussianFactor_insertAt_zero_eq_const] using
                  (longCodePaperRealChainNoisyBasisSumC_succ_eq_sum_tailCoeff_mul_activeGaussian
                    (q := q) (R := R) η k s c' x0 y)
        _ =
          ∑ b : LongCodeValue q,
            longCodePaperRealActiveUnscaled (q := q) η A b *
              longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y := by
                refine Finset.sum_congr rfl ?_
                intro b hb
                rw [hcoeff b]
    have habs :
        Complex.abs
          (∑ b : LongCodeValue q,
            longCodePaperRealActiveUnscaled (q := q) η A b *
              longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y)
          =
        |Complex.re
          (∑ b : LongCodeValue q,
            longCodePaperRealActiveUnscaled (q := q) η A b *
              longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y)| := by
      simpa [A] using
        abs_sum_mul_longCodePaperRealGaussianFactor_eq_abs_re_of_symm
          (q := q) (R := R + 1) (longCodePaperRealActiveUnscaled (q := q) η A) hAsymm' k y
    calc
      F y
          =
        Complex.abs
          (∑ b : LongCodeValue q,
            longCodePaperRealActiveUnscaled (q := q) η A b *
              longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y) ^ (3 : ℕ) := by
              simpa [F] using congrArg (fun z : ℂ => Complex.abs z ^ (3 : ℕ)) hfull
      _ =
        |Complex.re
          (∑ b : LongCodeValue q,
            longCodePaperRealActiveUnscaled (q := q) η A b *
              longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y)| ^ (3 : ℕ) := by
              rw [habs]
  simpa [F, c', A, x0, y, Function.comp, Function.uncurry,
    longCodePaperRealTailSplitMeasurableEquiv_apply] using hsum

lemma integrable_noisyTail_activeScaledSqMass_rpow_threeHalves
    {q R : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (xt : LongCodePoint q R) :
    Integrable
      (fun yt : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        (longCodePaperRealActiveScaledSqMass (q := q) η
          (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt))
        ^ (3 / 2 : ℝ))
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
  let μa : Measure (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) :=
    Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)
  let μt : Measure (Fin (longCodePaperRealGaussianDim q R) → ℝ) :=
    Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)
  let cube :
      (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) →
        (Fin (longCodePaperRealGaussianDim q R) → ℝ) → ℝ :=
    fun yk yt =>
      let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
        yt ((longCodePaperRealGaussianEquiv q R)
          (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
      let y :=
        longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
          (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
          yr
      |Complex.re
        (∑ b : LongCodeValue q,
          longCodePaperRealActiveUnscaled (q := q) η
              (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt) b *
            longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y)|
        ^ (3 : ℕ)
  let sq :
      (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) →
        (Fin (longCodePaperRealGaussianDim q R) → ℝ) → ℝ :=
    fun yk yt =>
      let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
        yt ((longCodePaperRealGaussianEquiv q R)
          (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
      let y :=
        longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
          (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
          yr
      |Complex.re
        (∑ b : LongCodeValue q,
          longCodePaperRealActiveUnscaled (q := q) η
              (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt) b *
            longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y)|
        ^ (2 : ℕ)
  have hcube_prod :=
    integrable_uncurry_noisyTailUnscaledCube
      (q := q) (R := R) (η := η) hη k s hs c hc xt
  have hsq_meas :
      Measurable (Function.uncurry sq) := by
    exact measurable_uncurry_noisyTailUnscaledSq
      (q := q) (R := R) (η := η) hη k s c xt
  have hsq32_int :
      Integrable (fun w => ((Function.uncurry sq) w) ^ (3 / 2 : ℝ)) (μa.prod μt) := by
    refine hcube_prod.congr ?_
    filter_upwards with w
    rcases w with ⟨yk, yt⟩
    let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
      yt ((longCodePaperRealGaussianEquiv q R)
        (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
    let y :=
      longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
        (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
        yr
    let z : ℝ :=
      |Complex.re
        (∑ b : LongCodeValue q,
          longCodePaperRealActiveUnscaled (q := q) η
              (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt) b *
            longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y)|
    have hz0 : 0 ≤ z := by positivity
    simpa [sq, cube, Function.uncurry, z] using
      (abs_pow_two_rpow_threeHalves z hz0).symm
  have hsq_prod :
      Integrable (Function.uncurry sq) (μa.prod μt) := by
    have hsq32_abs :
          Integrable (fun w => |Function.uncurry sq w| ^ (3 / 2 : ℝ)) (μa.prod μt) := by
        refine hsq32_int.congr ?_
        filter_upwards with w
        rcases w with ⟨yk, yt⟩
        have hsq_nonneg : 0 ≤ Function.uncurry sq (yk, yt) := by
          dsimp [Function.uncurry, sq]
          exact sq_nonneg _
        rw [abs_of_nonneg hsq_nonneg]
    exact integrable_of_integrable_rpow_threeHalves
      (μ := μa.prod μt)
      (f := Function.uncurry sq)
      hsq_meas.aestronglyMeasurable
      hsq32_abs
  have hsq_sec_int :
      Integrable
        (fun yt : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          ∫ yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ, sq yk yt ∂μa)
        μt := by
    simpa [Function.uncurry] using hsq_prod.integral_prod_right
  have hcube_sec_int :
      Integrable
        (fun yt : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          ∫ yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ, cube yk yt ∂μa)
        μt := by
    simpa [cube, Function.uncurry] using hcube_prod.integral_prod_right
  have hsq_swap_meas :
      Measurable
        (fun z : (Fin (longCodePaperRealGaussianDim q R) → ℝ) ×
            (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) =>
          sq z.2 z.1) := by
    change Measurable ((Function.uncurry sq) ∘ Prod.swap)
    exact hsq_meas.comp measurable_swap
  let Hsq : (Fin (longCodePaperRealGaussianDim q R) → ℝ) → ℝ := fun yt =>
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q) (fun yk => sq yk yt)
  let Hcube : (Fin (longCodePaperRealGaussianDim q R) → ℝ) → ℝ := fun yt =>
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q) (fun yk => cube yk yt)
  have hHsq_meas : Measurable Hsq := by
    unfold Hsq Gaussian.gaussianMean gaussianMean
    exact (MeasureTheory.StronglyMeasurable.integral_prod_right'
      hsq_swap_meas.stronglyMeasurable).measurable
  have hHcube_int : Integrable Hcube μt := by
    unfold Hcube Gaussian.gaussianMean gaussianMean
    simpa using hcube_sec_int
  have hpoint :
      ∀ yt,
        (longCodePaperRealActiveScaledSqMass (q := q) η
          (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt))
        ^ (3 / 2 : ℝ)
          ≤
        Hcube yt := by
    intro yt
    let B : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) → ℝ := fun yk =>
      cube yk yt
    have hB_int :
        Integrable B (Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)) := by
      simpa [B, cube] using
      integrable_active_noisyTailUnscaledCube
          (q := q) (R := R) (η := η) k s hs c hc xt yt
    have hB_nonneg : ∀ yk, 0 ≤ B yk := by
      intro yk
      positivity
    calc
      (longCodePaperRealActiveScaledSqMass (q := q) η
        (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt))
        ^ (3 / 2 : ℝ)
          =
      (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun yk => (B yk) ^ (2 / 3 : ℝ))) ^ (3 / 2 : ℝ) := by
          have hsqmass :
              Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
                (fun yk => sq yk yt)
                =
              longCodePaperRealActiveScaledSqMass (q := q) η
                (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt) := by
            calc
              Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
                  (fun yk => sq yk yt)
                  =
                Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
                  (fun yk =>
                    let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
                      yt ((longCodePaperRealGaussianEquiv q R)
                        (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
                    let y :=
                      longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
                        (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
                        yr
                    (Complex.re
                      (∑ b : LongCodeValue q,
                        longCodePaperRealActiveUnscaled (q := q) η
                            (longCodePaperRealChainNoisyTailCoeffC
                              (q := q) (R := R) η k s c xt yt) b *
                          longCodePaperRealGaussianFactor (q := q) (R := R + 1)
                            (fun _ => b) k y)) ^ (2 : ℕ)) := by
                    refine Gaussian.gaussianMean_eq_of_pointwise ?_
                    intro yk
                    have hsqabs : |Complex.re
                        (∑ b : LongCodeValue q,
                          longCodePaperRealActiveUnscaled (q := q) η
                              (longCodePaperRealChainNoisyTailCoeffC
                                (q := q) (R := R) η k s c xt yt) b *
                            longCodePaperRealGaussianFactor (q := q) (R := R + 1)
                              (fun _ => b) k
                              (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
                                (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
                                (fun i =>
                                  yt ((longCodePaperRealGaussianEquiv q R)
                                    (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2))))))| ^ (2 : ℕ)
                        =
                      (Complex.re
                        (∑ b : LongCodeValue q,
                          longCodePaperRealActiveUnscaled (q := q) η
                              (longCodePaperRealChainNoisyTailCoeffC
                                (q := q) (R := R) η k s c xt yt) b *
                            longCodePaperRealGaussianFactor (q := q) (R := R + 1)
                              (fun _ => b) k
                              (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
                                (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
                                (fun i =>
                                  yt ((longCodePaperRealGaussianEquiv q R)
                                    (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2))))))) ^ (2 : ℕ) := by
                      rw [sq_abs]
                    simp [sq]
              _ = longCodePaperRealActiveScaledSqMass (q := q) η
                    (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt) := by
                  simpa using
                    gaussianMean_sq_unscaledTailCoeff_eq_activeScaledSqMass
                      (q := q) (R := R) (η := η) k s c
                      (longCodePointInsertAt (q := q) k 0 xt) yt
          rw [← hsqmass]
          congr 1
          refine Gaussian.gaussianMean_eq_of_pointwise ?_
          intro yk
          let z : ℝ := |Complex.re
            (∑ b : LongCodeValue q,
              longCodePaperRealActiveUnscaled (q := q) η
                  (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt) b *
                longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k
                  (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
                    (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
                    (fun i =>
                      yt ((longCodePaperRealGaussianEquiv q R)
                        (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2))))))|
          have hz0 : 0 ≤ z := by positivity
          simpa [B, cube, sq, z] using (abs_pow_three_rpow_twoThird z hz0).symm
      _ ≤ Hcube yt := by
          simpa [Hcube, B, cube] using
            gaussianMean_rpow_threeHalves_gaussianMean_rpow_twoThird_le_gaussianMean
              (longCodePaperRealActiveGaussianDim q) B hB_int hB_nonneg
  have hmajor_meas :
      Measurable
        (fun yt : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          (longCodePaperRealActiveScaledSqMass (q := q) η
            (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt))
          ^ (3 / 2 : ℝ)) := by
    have hsqmass :
        (fun yt : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          longCodePaperRealActiveScaledSqMass (q := q) η
            (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt))
          = Hsq := by
      funext yt
      symm
      calc
        Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q) (fun yk => sq yk yt)
            =
          Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
            (fun yk =>
              let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
                yt ((longCodePaperRealGaussianEquiv q R)
                  (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
              let y :=
                longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
                  (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
                  yr
              (Complex.re
                (∑ b : LongCodeValue q,
                  longCodePaperRealActiveUnscaled (q := q) η
                      (longCodePaperRealChainNoisyTailCoeffC
                        (q := q) (R := R) η k s c xt yt) b *
                    longCodePaperRealGaussianFactor (q := q) (R := R + 1)
                      (fun _ => b) k y)) ^ (2 : ℕ)) := by
                refine Gaussian.gaussianMean_eq_of_pointwise ?_
                intro yk
                simp [sq, sq_abs]
        _ = _ := by
            simpa using
              gaussianMean_sq_unscaledTailCoeff_eq_activeScaledSqMass
                (q := q) (R := R) (η := η) k s c
                (longCodePointInsertAt (q := q) k 0 xt) yt
    have hsqmass_rpow :
        (fun yt : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          (longCodePaperRealActiveScaledSqMass (q := q) η
            (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt))
          ^ (3 / 2 : ℝ))
          =
        fun yt : Fin (longCodePaperRealGaussianDim q R) → ℝ => (Hsq yt) ^ (3 / 2 : ℝ) := by
          funext yt
          exact congrArg (fun t : ℝ => t ^ (3 / 2 : ℝ)) (congrFun hsqmass yt)
    rw [hsqmass_rpow]
    exact
      (Real.continuous_rpow_const (show 0 ≤ (3 / 2 : ℝ) by positivity)).measurable.comp
        hHsq_meas
  refine Integrable.mono' hHcube_int hmajor_meas.aestronglyMeasurable ?_
  filter_upwards with yt
  have hbase_nonneg :
      0 ≤ longCodePaperRealActiveScaledSqMass (q := q) η
        (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt) := by
    unfold longCodePaperRealActiveScaledSqMass longCodePaperRealActiveBase
      longCodePaperRealActiveScaledCoeff longCodePaperRealActiveCoeff
    positivity
  have hnonnegL :
      0 ≤
        (longCodePaperRealActiveScaledSqMass (q := q) η
          (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt))
        ^ (3 / 2 : ℝ) := by
    exact Real.rpow_nonneg hbase_nonneg _
  have hnonnegR : 0 ≤ Hcube yt := by
    unfold Hcube Gaussian.gaussianMean gaussianMean
    exact MeasureTheory.integral_nonneg_of_ae
      (Filter.Eventually.of_forall (fun yk => by positivity))
  simpa [Real.norm_eq_abs, abs_of_nonneg hnonnegL, abs_of_nonneg hnonnegR] using hpoint yt

lemma avg_gaussianMean_abs_longCodePaperRealChainPoly_insertAt_le_activeScaledSqMass
    {q R : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (hdisc : MooUniformQaryPaperRealCoordLocalAffineHypercontractive q η)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (d : ℕ)
    (hsdeg : ∀ β ∈ s, longCodeDegree (q := q) β ≤ d)
    (xt : LongCodePoint q R) :
    Probability.avg (fun a : LongCodeValue q =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
        (fun y =>
          |longCodePaperRealChainPoly (q := q) (R := R + 1) (1 - η) d
            (longCodeSparseBasisSumR (q := q) (R := R + 1) s c) k.1
            (longCodePointInsertAt (q := q) k a xt) y| ^ (3 : ℕ)))
      ≤
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
      (fun y =>
        (longCodePaperRealActiveScaledSqMass (q := q) η
          (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
            xt (longCodePointTailGaussian (q := q) k y))) ^ (3 / 2 : ℝ)) := by
  let xBase : LongCodePoint q (R + 1) := longCodePointInsertAt (q := q) k 0 xt
  let F : LongCodeValue q → (Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) → ℝ :=
    fun a y =>
      |longCodePaperRealChainPoly (q := q) (R := R + 1) (1 - η) d
        (longCodeSparseBasisSumR (q := q) (R := R + 1) s c) k.1
        (longCodePointInsertAt (q := q) k a xt) y| ^ (3 : ℕ)
  let G : (Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) → ℝ := fun y =>
    (longCodePaperRealActiveScaledSqMass (q := q) η
      (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
        xt (longCodePointTailGaussian (q := q) k y))) ^ (3 / 2 : ℝ)
  have hleft_int :
      Integrable
        (fun y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ =>
          Probability.avg (fun a : LongCodeValue q => F a y))
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q (R + 1))) := by
    unfold Probability.avg F
    have hsum :
        Integrable
          (fun y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ =>
            ∑ a : LongCodeValue q,
              |longCodePaperRealChainPoly (q := q) (R := R + 1) (1 - η) d
                (longCodeSparseBasisSumR (q := q) (R := R + 1) s c) k.1
                (longCodePointInsertAt (q := q) k a xt) y| ^ (3 : ℕ))
          (Gaussian.gaussianPi (longCodePaperRealGaussianDim q (R + 1))) := by
      refine MeasureTheory.integrable_finsetSum _ fun a _ => ?_
      simpa using
        integrable_abs_cube_longCodePaperRealChainPoly
          (q := q) (R := R + 1) (1 - η) d
          (longCodeSparseBasisSumR (q := q) (R := R + 1) s c) k.1
          (longCodePointInsertAt (q := q) k a xt)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hsum.const_mul ((Fintype.card (LongCodeValue q) : ℝ)⁻¹)
  have hright_base_int :
      Integrable
        (fun yt : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          (longCodePaperRealActiveScaledSqMass (q := q) η
            (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt))
            ^ (3 / 2 : ℝ))
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
    exact integrable_noisyTail_activeScaledSqMass_rpow_threeHalves
      (q := q) (R := R) (η := η) hη k s hs c hc xt
  have hright_int :
      Integrable
        (fun y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ =>
          G y)
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q (R + 1))) := by
    simpa [G] using
      integrable_longCodePointTailGaussian_of_integrable
        (q := q) (R := R) k
        (fun yt : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          (longCodePaperRealActiveScaledSqMass (q := q) η
            (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt))
          ^ (3 / 2 : ℝ))
        hright_base_int
  have hpoint :
      ∀ y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ,
        Probability.avg (fun a : LongCodeValue q => F a y) ≤ G y := by
    intro y
    have hupdate :
        ∀ a : LongCodeValue q,
          Function.update xBase k a = longCodePointInsertAt (q := q) k a xt := by
      intro a
      simp [xBase, longCodePointInsertAt]
    simpa [xBase, F, G, hupdate] using
      avg_abs_longCodePaperRealChainPoly_update_le_activeScaledSqMass
        (q := q) (R := R) hη hdisc k s hs c hc d hsdeg xBase y
  have hmono :
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
        (fun y =>
          Probability.avg (fun a : LongCodeValue q => F a y))
        ≤
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
        G := by
    refine gaussianMean_mono_of_integrable
      (n := longCodePaperRealGaussianDim q (R + 1))
      hleft_int
      hright_int ?_
    exact hpoint
  rw [avg_gaussianMean_comm (n := longCodePaperRealGaussianDim q (R + 1))
    (g := F) (hg_int := fun a =>
      integrable_abs_cube_longCodePaperRealChainPoly
        (q := q) (R := R + 1) (1 - η) d
        (longCodeSparseBasisSumR (q := q) (R := R + 1) s c) k.1
        (longCodePointInsertAt (q := q) k a xt))]
  exact hmono

theorem avg_gaussianMean_abs_longCodePaperRealChainPoly_le_avg_gaussianMean_activeScaledSqMass
    {q R : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (hdisc : MooUniformQaryPaperRealCoordLocalAffineHypercontractive q η)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (d : ℕ)
    (hsdeg : ∀ β ∈ s, longCodeDegree (q := q) β ≤ d) :
    let h :=
      longCodeSparseBasisSumR (q := q) (R := R + 1) s c
    Probability.avg (fun x : LongCodePoint q (R + 1) =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
        (fun y =>
          |longCodePaperRealChainPoly (q := q) (R := R + 1) (1 - η) d h k.1 x y| ^ (3 : ℕ))) ≤
    Probability.avg (fun xt : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
        (fun y =>
          (longCodePaperRealActiveScaledSqMass (q := q) η
            (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
              xt (longCodePointTailGaussian (q := q) k y))) ^ (3 / 2 : ℝ))) := by
  dsimp
  rw [avg_longCodePoint_eq_avg_split_active (q := q) (R := R) k
    (fun x : LongCodePoint q (R + 1) =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
        (fun y =>
          |longCodePaperRealChainPoly (q := q) (R := R + 1) (1 - η) d
            (longCodeSparseBasisSumR (q := q) (R := R + 1) s c) k.1 x y| ^ (3 : ℕ)))]
  have hswap :
      Probability.avg (fun p : LongCodeValue q × LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
          (fun y =>
            |longCodePaperRealChainPoly (q := q) (R := R + 1) (1 - η) d
              (longCodeSparseBasisSumR (q := q) (R := R + 1) s c) k.1
              (longCodePointInsertAt (q := q) k p.1 p.2) y| ^ (3 : ℕ)))
        =
      Probability.avg (fun p : LongCodePoint q R × LongCodeValue q =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
          (fun y =>
            |longCodePaperRealChainPoly (q := q) (R := R + 1) (1 - η) d
              (longCodeSparseBasisSumR (q := q) (R := R + 1) s c) k.1
              (longCodePointInsertAt (q := q) k p.2 p.1) y| ^ (3 : ℕ))) := by
    exact UniqueGames.avg_equiv (e := Equiv.prodComm (LongCodeValue q) (LongCodePoint q R))
      (fun p : LongCodeValue q × LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
          (fun y =>
            |longCodePaperRealChainPoly (q := q) (R := R + 1) (1 - η) d
              (longCodeSparseBasisSumR (q := q) (R := R + 1) s c) k.1
              (longCodePointInsertAt (q := q) k p.1 p.2) y| ^ (3 : ℕ)))
      (fun p : LongCodePoint q R × LongCodeValue q =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
          (fun y =>
            |longCodePaperRealChainPoly (q := q) (R := R + 1) (1 - η) d
              (longCodeSparseBasisSumR (q := q) (R := R + 1) s c) k.1
              (longCodePointInsertAt (q := q) k p.2 p.1) y| ^ (3 : ℕ)))
      (fun p => rfl)
  rw [hswap]
  rw [← avg_avg_eq_avg_prod
    (f := fun xt : LongCodePoint q R => fun a : LongCodeValue q =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
        (fun y =>
          |longCodePaperRealChainPoly (q := q) (R := R + 1) (1 - η) d
            (longCodeSparseBasisSumR (q := q) (R := R + 1) s c) k.1
            (longCodePointInsertAt (q := q) k a xt) y| ^ (3 : ℕ)))]
  exact Slice.avg_le_avg_of_mono (α := LongCodePoint q R) (fun xt _ => by
    simpa using
      avg_gaussianMean_abs_longCodePaperRealChainPoly_insertAt_le_activeScaledSqMass
        (q := q) (R := R) hη hdisc k s hs c hc d hsdeg xt)

lemma gaussianMean_abs_longCodePaperRealChainPoly_succ_insertAt_le_activeScaledSqMass
    {q R : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (hgauss : MooGaussianPaperRealCoordLocalAffineHypercontractive q η)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (d : ℕ)
    (hsdeg : ∀ β ∈ s, longCodeDegree (q := q) β ≤ d)
    (a : LongCodeValue q)
    (xt : LongCodePoint q R) :
    let x0 : LongCodePoint q (R + 1) := longCodePointInsertAt (q := q) k a xt
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
      (fun y =>
        |longCodePaperRealChainPoly (q := q) (R := R + 1) (1 - η) d
          (longCodeSparseBasisSumR (q := q) (R := R + 1) s c) (k.1 + 1) x0 y|
          ^ (3 : ℕ))
      ≤
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun yt =>
        (longCodePaperRealActiveScaledSqMass (q := q) η
          (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt))
          ^ (3 / 2 : ℝ)) := by
  dsimp
  let x0 : LongCodePoint q (R + 1) := longCodePointInsertAt (q := q) k a xt
  let G :
      (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) →
        (Fin (longCodePaperRealGaussianDim q R) → ℝ) → ℝ := fun yk yt =>
      let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
        yt ((longCodePaperRealGaussianEquiv q R)
          (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
      let y :=
        longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
          (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
          yr
      |longCodePaperRealChainPoly (q := q) (R := R + 1) (1 - η) d
        (longCodeSparseBasisSumR (q := q) (R := R + 1) s c)
        (k.1 + 1) x0 y| ^ (3 : ℕ)
  have hG_prod_int :
      Integrable (Function.uncurry G)
        ((Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)).prod
          (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R))) := by
    let F : (Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) → ℝ := fun y =>
      |longCodePaperRealChainPoly (q := q) (R := R + 1) (1 - η) d
        (longCodeSparseBasisSumR (q := q) (R := R + 1) s c)
        (k.1 + 1) x0 y| ^ (3 : ℕ)
    have hF_int : Integrable F (Gaussian.gaussianPi (longCodePaperRealGaussianDim q (R + 1))) := by
      simpa [F] using
        integrable_abs_cube_longCodePaperRealChainPoly
          (q := q) (R := R + 1) (1 - η) d
          (longCodeSparseBasisSumR (q := q) (R := R + 1) s c)
          (k.1 + 1) x0
    have hcomp :=
      (longCodePaperRealTailSplitMeasurableEquiv_measurePreserving
        (q := q) (R := R) k).integrable_comp_of_integrable hF_int
    refine hcomp.congr ?_
    filter_upwards with w
    rcases w with ⟨yk, yt⟩
    simp [F, G, Function.uncurry, longCodePaperRealTailSplitMeasurableEquiv_apply]
  have hleft_int :
      Integrable
        (fun yt : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
            (fun yk => G yk yt))
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
    unfold Gaussian.gaussianMean gaussianMean
    simpa [G, Function.uncurry] using hG_prod_int.integral_prod_right
  have hright_int :
      Integrable
        (fun yt : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          (longCodePaperRealActiveScaledSqMass (q := q) η
            (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt))
          ^ (3 / 2 : ℝ))
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
    exact integrable_noisyTail_activeScaledSqMass_rpow_threeHalves
      (q := q) (R := R) (η := η) hη k s hs c hc xt
  have hsplit :
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
        (fun y =>
          |longCodePaperRealChainPoly (q := q) (R := R + 1) (1 - η) d
            (longCodeSparseBasisSumR (q := q) (R := R + 1) s c)
            (k.1 + 1) x0 y| ^ (3 : ℕ))
        =
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun yt =>
          Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
            (fun yk => G yk yt)) := by
    simpa [x0, G, longCodePaperRealChainPoly_succ_eq_base_add_gaussianBlock] using
      gaussianMean_longCodePaperRealChainPointwise_eq_tailSplit_of_integrable
        (q := q) (R := R) (1 - η) d k
        (longCodeSparseBasisSumR (q := q) (R := R + 1) s c)
        (fun z => |z| ^ (3 : ℕ)) x0
        (by
          simpa [longCodePaperRealChainPoly_succ_eq_base_add_gaussianBlock] using
            integrable_abs_cube_longCodePaperRealChainPoly
              (q := q) (R := R + 1) (1 - η) d
              (longCodeSparseBasisSumR (q := q) (R := R + 1) s c)
              (k.1 + 1) x0)
  have hmono :
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun yt =>
          Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
            (fun yk => G yk yt))
      ≤
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun yt =>
          (longCodePaperRealActiveScaledSqMass (q := q) η
            (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt))
          ^ (3 / 2 : ℝ)) := by
    refine gaussianMean_mono_of_integrable
      (n := longCodePaperRealGaussianDim q R)
      hleft_int
      hright_int ?_
    intro yt
    simpa [x0, G] using
      gaussianMean_abs_longCodePaperRealChainPoly_succ_le_activeScaledSqMass
        (q := q) (R := R) hη hgauss k s hs c hc d hsdeg x0 yt
  exact hsplit.le.trans hmono

theorem avg_gaussianMean_abs_longCodePaperRealChainPoly_succ_le_avg_gaussianMean_activeScaledSqMass
    {q R : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (hgauss : MooGaussianPaperRealCoordLocalAffineHypercontractive q η)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (d : ℕ)
    (hsdeg : ∀ β ∈ s, longCodeDegree (q := q) β ≤ d) :
    let h :=
      longCodeSparseBasisSumR (q := q) (R := R + 1) s c
    Probability.avg (fun x : LongCodePoint q (R + 1) =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
        (fun y =>
          |longCodePaperRealChainPoly (q := q) (R := R + 1) (1 - η) d h (k.1 + 1) x y|
            ^ (3 : ℕ))) ≤
    Probability.avg (fun xt : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun yt =>
          (longCodePaperRealActiveScaledSqMass (q := q) η
            (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt))
            ^ (3 / 2 : ℝ))) := by
  dsimp
  rw [avg_longCodePoint_eq_avg_split_active (q := q) (R := R) k
    (fun x : LongCodePoint q (R + 1) =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
        (fun y =>
          |longCodePaperRealChainPoly (q := q) (R := R + 1) (1 - η) d
            (longCodeSparseBasisSumR (q := q) (R := R + 1) s c)
            (k.1 + 1) x y| ^ (3 : ℕ)))]
  have hright :
      Probability.avg (fun xt : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun yt =>
            (longCodePaperRealActiveScaledSqMass (q := q) η
              (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt))
              ^ (3 / 2 : ℝ)))
        =
      Probability.avg (fun p : LongCodeValue q × LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun yt =>
            (longCodePaperRealActiveScaledSqMass (q := q) η
              (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c p.2 yt))
              ^ (3 / 2 : ℝ))) := by
    calc
      Probability.avg (fun xt : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun yt =>
            (longCodePaperRealActiveScaledSqMass (q := q) η
              (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt))
              ^ (3 / 2 : ℝ)))
          =
      Probability.avg (fun _a : LongCodeValue q =>
        Probability.avg (fun xt : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun yt =>
              (longCodePaperRealActiveScaledSqMass (q := q) η
                (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt))
                ^ (3 / 2 : ℝ)))) := by
            symm
            simpa using
              (Probability.avg_const (α := LongCodeValue q)
                (c := Probability.avg (fun xt : LongCodePoint q R =>
                  Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                    (fun yt =>
                      (longCodePaperRealActiveScaledSqMass (q := q) η
                        (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt))
                        ^ (3 / 2 : ℝ)))))
      _ =
      Probability.avg (fun p : LongCodeValue q × LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun yt =>
            (longCodePaperRealActiveScaledSqMass (q := q) η
              (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c p.2 yt))
              ^ (3 / 2 : ℝ))) := by
            simpa using
              (avg_avg_eq_avg_prod
                (f := fun _a : LongCodeValue q => fun xt : LongCodePoint q R =>
                  Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                    (fun yt =>
                      (longCodePaperRealActiveScaledSqMass (q := q) η
                        (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt))
                        ^ (3 / 2 : ℝ))))
  rw [hright]
  exact Slice.avg_le_avg_of_mono (α := LongCodeValue q × LongCodePoint q R) (fun p _ => by
    simpa using
      gaussianMean_abs_longCodePaperRealChainPoly_succ_insertAt_le_activeScaledSqMass
        (q := q) (R := R) hη hgauss k s hs c hc d hsdeg p.1 p.2)

end

end UniqueGames.ConstantRegime
