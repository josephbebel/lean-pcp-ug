import UniqueGames.ConstantRegime.RealChain.Gaussian.Resampling
import UniqueGames.ConstantRegime.RealChain.DiscreteReality

/-!
# UniqueGames.ConstantRegime.RealChain.Square

Exact second-moment conservation along the corrected real-basis replacement chain.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory

noncomputable section

lemma mooUniformThirdDerivBound_sq_zero :
    MooUniformThirdDerivBound (fun t : ℝ => t ^ (2 : ℕ)) 0 := by
  constructor
  · simpa using (contDiff_id.pow 2 : ContDiff ℝ 3 (fun t : ℝ => t ^ (2 : ℕ)))
  · intro t
    simp

theorem longCodePaperRealChainTestAverage_sq_succ_eq
    {q R : ℕ} [NeZero q] [NeZero R]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (k : ℕ) (hk : k < R) :
    longCodePaperRealChainTestAverage (q := q) (R := R) γ d h (fun t : ℝ => t ^ (2 : ℕ)) (k + 1)
      =
    longCodePaperRealChainTestAverage (q := q) (R := R) γ d h (fun t : ℝ => t ^ (2 : ℕ)) k := by
  let D : LongCodePoint q R → ℝ := fun x =>
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun y =>
        longCodePaperRealChainDiscreteEval
          (q := q) (R := R) γ d ⟨k, hk⟩ h (fun t : ℝ => t ^ (2 : ℕ)) x y)
  let G : LongCodePoint q R → ℝ := fun x =>
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun y =>
        longCodePaperRealChainGaussianEval
          (q := q) (R := R) γ d ⟨k, hk⟩ h (fun t : ℝ => t ^ (2 : ℕ)) x y)
  let Δdg : ℝ :=
    Probability.avg (fun x : LongCodePoint q R => D x - G x)
  let Δgd : ℝ :=
    Probability.avg (fun x : LongCodePoint q R => G x - D x)
  have hbound :=
    abs_avg_longCodePaperRealChainCommonApprox_le
      (q := q) (R := R) γ d ⟨k, hk⟩ h (fun t : ℝ => t ^ (2 : ℕ)) 0
      mooUniformThirdDerivBound_sq_zero
  have hΔdg_eq :
      Δdg =
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              longCodePaperRealChainDiscreteEval
                (q := q) (R := R) γ d ⟨k, hk⟩ h (fun t : ℝ => t ^ (2 : ℕ)) x y -
              longCodePaperRealChainGaussianEval
                (q := q) (R := R) γ d ⟨k, hk⟩ h (fun t : ℝ => t ^ (2 : ℕ)) x y)) := by
    unfold Δdg D G
    refine avg_congr ?_
    intro x
    exact (gaussianMean_sub
      (integrable_longCodePaperRealChainDiscreteEval_of_thirdDerivBound
        (q := q) (R := R) γ d ⟨k, hk⟩ h (fun t : ℝ => t ^ (2 : ℕ)) 0
        mooUniformThirdDerivBound_sq_zero x)
      (integrable_longCodePaperRealChainGaussianEval_of_thirdDerivBound
        (q := q) (R := R) γ d ⟨k, hk⟩ h (fun t : ℝ => t ^ (2 : ℕ)) 0
        mooUniformThirdDerivBound_sq_zero x)).symm
  have hΔdg : Δdg = 0 := by
    rw [hΔdg_eq]
    simpa using hbound
  have hswap : Δgd = -Δdg := by
    calc
      Δgd = Probability.avg G - Probability.avg D := by
        simp [Δgd, G, D, Probability.avg_sub]
      _ = -(Probability.avg D - Probability.avg G) := by
        ring
      _ = -Δdg := by
        simp [Δdg, G, D, Probability.avg_sub]
  have hΔgd : Δgd = 0 := by
    rw [hswap, hΔdg]
    ring
  have havg_diff : Probability.avg G - Probability.avg D = 0 := by
    calc
      Probability.avg G - Probability.avg D = Δgd := by
        simp [Δgd, Probability.avg_sub]
      _ = 0 := hΔgd
  have hgauss :
      Probability.avg (fun x : LongCodePoint q R => G x) =
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              (fun t : ℝ => t ^ (2 : ℕ))
                (longCodePaperRealChainBase (q := q) (R := R) γ d ⟨k, hk⟩ h x y +
                  longCodePaperRealChainGaussianBlock
                    (q := q) (R := R) γ d ⟨k, hk⟩ h x y))) := by
    refine avg_congr ?_
    intro x
    exact gaussianMean_longCodePaperRealChainGaussianEval_eq_pointwise_of_thirdDerivBound
      (q := q) (R := R) γ d ⟨k, hk⟩ h (fun t : ℝ => t ^ (2 : ℕ)) 0
      mooUniformThirdDerivBound_sq_zero x
  have hdisc :
      Probability.avg (fun x : LongCodePoint q R => D x) =
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              (fun t : ℝ => t ^ (2 : ℕ))
                (longCodePaperRealChainBase (q := q) (R := R) γ d ⟨k, hk⟩ h x y +
                  longCodePaperRealChainDiscreteBlock
                    (q := q) (R := R) γ d ⟨k, hk⟩ h x y))) := by
    simpa [D] using
      avg_gaussianMean_longCodePaperRealChainDiscreteEval_eq_pointwise_of_thirdDerivBound
        (q := q) (R := R) γ d ⟨k, hk⟩ h (fun t : ℝ => t ^ (2 : ℕ)) 0
        mooUniformThirdDerivBound_sq_zero
  have hinc :=
    longCodePaperRealChainTestAverage_succ_sub
      (q := q) (R := R) γ d h (fun t : ℝ => t ^ (2 : ℕ)) (hk := hk)
  rw [← hgauss, ← hdisc] at hinc
  have hdiff :
      longCodePaperRealChainTestAverage (q := q) (R := R) γ d h (fun t : ℝ => t ^ (2 : ℕ)) (k + 1) -
        longCodePaperRealChainTestAverage (q := q) (R := R) γ d h (fun t : ℝ => t ^ (2 : ℕ)) k = 0 := by
    rw [hinc, havg_diff]
  exact sub_eq_zero.mp hdiff

theorem longCodePaperRealChainTestAverage_sq_eq_zero
    {q R : ℕ} [NeZero q] [NeZero R]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    ∀ k : ℕ, k ≤ R →
      longCodePaperRealChainTestAverage (q := q) (R := R) γ d h (fun t : ℝ => t ^ (2 : ℕ)) k
        =
      longCodePaperRealChainTestAverage (q := q) (R := R) γ d h (fun t : ℝ => t ^ (2 : ℕ)) 0
  | 0, _ => rfl
  | k + 1, hk => by
      have hklt : k < R := Nat.lt_of_succ_le hk
      calc
        longCodePaperRealChainTestAverage (q := q) (R := R) γ d h (fun t : ℝ => t ^ (2 : ℕ))
            (k + 1)
          =
        longCodePaperRealChainTestAverage (q := q) (R := R) γ d h (fun t : ℝ => t ^ (2 : ℕ)) k :=
            longCodePaperRealChainTestAverage_sq_succ_eq (q := q) (R := R) γ d h k hklt
        _ =
        longCodePaperRealChainTestAverage (q := q) (R := R) γ d h (fun t : ℝ => t ^ (2 : ℕ)) 0 :=
            longCodePaperRealChainTestAverage_sq_eq_zero (q := q) (R := R) γ d h k
              (Nat.le_of_lt hklt)

end

end UniqueGames.ConstantRegime
