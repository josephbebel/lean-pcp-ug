import Invariance.Mossel.MIST.Pair.Smoothing

/-!
# Weighted diagonal smoothing for Mossel's MIST theorem

In the proof of Theorem 6.3 (Majority is Stablest, MIST) of Mossel, *Gaussian bounds for noise
correlation of functions*, the singular value decomposition of the correlated space does not make
every nonconstant coefficient multiplier exactly `ρ^degree`. It gives diagonal singular-value
weights whose absolute value is bounded by `ρ^degree`. This file proves the smoothing step
(Lemma 6.1) in that weighted form.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace MultilinearCoefficientModel

variable {n m : ℕ}

/--
Scalar cutoff estimate for a two-sided Bonami smoothing multiplier.

If the diagonal weight at degree `d` is bounded by `ρ^d`, while
`ρ^D ≤ β` and `1 - θ^D ≤ β`, then replacing both sides by their
`T_θ` smoothings changes that single diagonal multiplier by at most `2β`.
-/
theorem abs_weighted_twoSidedNoiseMultiplier_le_of_cutoff
    {ρ θ β w : ℝ} {D d : ℕ}
    (hβ0 : 0 ≤ β)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hρD : ρ ^ D ≤ β)
    (hθD : 1 - θ ^ D ≤ β)
    (hw : |w| ≤ ρ ^ d) :
    |w * (1 - θ ^ d * θ ^ d)| ≤ 2 * β := by
  by_cases hdD : d ≤ D
  · have hθD_le_d : θ ^ D ≤ θ ^ d :=
      pow_le_pow_of_le_one hθ0 hθ1 hdD
    have hθd0 : 0 ≤ θ ^ d := pow_nonneg hθ0 d
    have hθd1 : θ ^ d ≤ 1 := pow_le_one₀ hθ0 hθ1
    have hdrop : 1 - θ ^ d ≤ β := by
      linarith
    have hfactor_nonneg : 0 ≤ 1 - θ ^ d * θ ^ d := by
      nlinarith
    have hfactor : |1 - θ ^ d * θ ^ d| ≤ 2 * β := by
      rw [abs_of_nonneg hfactor_nonneg]
      nlinarith
    have hw1 : |w| ≤ 1 :=
      hw.trans (pow_le_one₀ hρ0 hρ1)
    calc
      |w * (1 - θ ^ d * θ ^ d)|
          = |w| * |1 - θ ^ d * θ ^ d| := abs_mul w _
      _ ≤ 1 * (2 * β) :=
          mul_le_mul hw1 hfactor (abs_nonneg _) zero_le_one
      _ = 2 * β := by ring
  · have hDle : D ≤ d := Nat.le_of_lt (Nat.lt_of_not_ge hdD)
    have hρd_le_D : ρ ^ d ≤ ρ ^ D :=
      pow_le_pow_of_le_one hρ0 hρ1 hDle
    have hwβ : |w| ≤ β :=
      hw.trans (hρd_le_D.trans hρD)
    have hθd0 : 0 ≤ θ ^ d := pow_nonneg hθ0 d
    have hθd1 : θ ^ d ≤ 1 := pow_le_one₀ hθ0 hθ1
    have hfactor_nonneg : 0 ≤ 1 - θ ^ d * θ ^ d := by
      nlinarith
    have hfactor : |1 - θ ^ d * θ ^ d| ≤ 2 := by
      rw [abs_of_nonneg hfactor_nonneg]
      nlinarith
    calc
      |w * (1 - θ ^ d * θ ^ d)|
          = |w| * |1 - θ ^ d * θ ^ d| := abs_mul w _
      _ ≤ β * 2 :=
          mul_le_mul hwβ hfactor (abs_nonneg _) hβ0
      _ = 2 * β := by ring

/--
Weighted version of Lemma 6.1 of Mossel's paper.

The diagonal weights may be arbitrary signed singular-value products, provided
their absolute values are bounded by `ρ^degree`.
-/
theorem abs_diagonalCenteredBilinear_sub_noise_noise_le_of_weightBound_cutoff
    (p q : MultilinearCoefficientModel n m)
    (w : MultiIndex n m → ℝ)
    {ρ θ β : ℝ} {D : ℕ}
    (hβ0 : 0 ≤ β)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hρD : ρ ^ D ≤ β)
    (hθD : 1 - θ ^ D ≤ β)
    (hpvar : p.variance ≤ 1) (hqvar : q.variance ≤ 1)
    (hw :
      ∀ σ : MultiIndex n m, σ ≠ zeroMultiIndex n m →
        |w σ| ≤ ρ ^ p.degree σ) :
    |diagonalCenteredBilinear p q w -
      diagonalCenteredBilinear (p.noise θ) (q.noise θ) w|
      ≤ 2 * β := by
  classical
  have hdiff :
      diagonalCenteredBilinear p q w -
          diagonalCenteredBilinear (p.noise θ) (q.noise θ) w
        =
      diagonalCenteredBilinear p q
        (fun σ : MultiIndex n m =>
          w σ * (1 - θ ^ p.degree σ * θ ^ p.degree σ)) := by
    unfold diagonalCenteredBilinear
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro σ _hσ
    by_cases hzero : σ = zeroMultiIndex n m
    · simp [hzero]
    · simp [hzero, noise]
      rw [show q.degree σ = p.degree σ by rfl]
      ring
  have hweight :
      ∀ σ : MultiIndex n m, σ ≠ zeroMultiIndex n m →
        |w σ * (1 - θ ^ p.degree σ * θ ^ p.degree σ)| ≤ 2 * β := by
    intro σ hσ
    exact abs_weighted_twoSidedNoiseMultiplier_le_of_cutoff
      hβ0 hρ0 hρ1 hθ0 hθ1 hρD hθD (hw σ hσ)
  have hbase :
      |diagonalCenteredBilinear p q
          (fun σ : MultiIndex n m =>
            w σ * (1 - θ ^ p.degree σ * θ ^ p.degree σ))|
        ≤
      (2 * β) * (Real.sqrt p.variance * Real.sqrt q.variance) :=
    abs_diagonalCenteredBilinear_le p q (by nlinarith) hweight
  have hsqrtP : Real.sqrt p.variance ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hpvar
  have hsqrtQ : Real.sqrt q.variance ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hqvar
  have hprod :
      Real.sqrt p.variance * Real.sqrt q.variance ≤ 1 := by
    have hPnon : 0 ≤ Real.sqrt p.variance := Real.sqrt_nonneg _
    have hQnon : 0 ≤ Real.sqrt q.variance := Real.sqrt_nonneg _
    nlinarith
  calc
    |diagonalCenteredBilinear p q w -
        diagonalCenteredBilinear (p.noise θ) (q.noise θ) w|
        =
      |diagonalCenteredBilinear p q
        (fun σ : MultiIndex n m =>
          w σ * (1 - θ ^ p.degree σ * θ ^ p.degree σ))| := by
        rw [hdiff]
    _ ≤ (2 * β) * (Real.sqrt p.variance * Real.sqrt q.variance) := hbase
    _ ≤ (2 * β) * 1 := by
        exact mul_le_mul_of_nonneg_left hprod (by nlinarith)
    _ = 2 * β := by ring

end MultilinearCoefficientModel

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m N : ℕ}

/--
Weighted diagonal form of the raw left/right correlated product: the product of the means plus
the `w`-weighted diagonal centered bilinear form of the two source coefficient models.
-/
def pairBonamiWeightedDiagonalRawProductForm
    {PX : ℕ → FiniteProbabilityMass X}
    {PY : ℕ → FiniteProbabilityMass Y}
    (EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PX i) m)
    (EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PY i) m)
    (N : ℕ) (w : MultiIndex (N + 1) m → ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) : ℝ :=
  pairBonamiMeanProduct PX PY N f g +
    MultilinearCoefficientModel.diagonalCenteredBilinear
      (pairLeftSourceModel EX N f) (pairRightSourceModel EY N g) w

/--
Weighted diagonal form after Bonami smoothing both sides: as
`pairBonamiWeightedDiagonalRawProductForm`, with both coefficient models replaced by their
`T_{1-γ}` noise images.
-/
def pairBonamiWeightedDiagonalSmoothedProductForm
    {PX : ℕ → FiniteProbabilityMass X}
    {PY : ℕ → FiniteProbabilityMass Y}
    (EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PX i) m)
    (EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PY i) m)
    (N : ℕ) (w : MultiIndex (N + 1) m → ℝ) (γ : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) : ℝ :=
  pairBonamiMeanProduct PX PY N f g +
    MultilinearCoefficientModel.diagonalCenteredBilinear
      ((pairLeftSourceModel EX N f).noise (1 - γ))
      ((pairRightSourceModel EY N g).noise (1 - γ)) w

/--
Weighted diagonal representation of the left/right source product: every nonconstant weight
satisfies `|w σ| ≤ ρ^degree σ`, and both the raw and the Bonami-smoothed product averages equal
their weighted diagonal forms.

The weight bound is the finite coefficient form of the singular-value (maximal correlation)
bound used in the proof of Theorem 6.3.
-/
structure PairBonamiWeightedDiagonalProductLaw
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (PX : ℕ → FiniteProbabilityMass X)
    (PY : ℕ → FiniteProbabilityMass Y)
    (EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PX i) m)
    (EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PY i) m)
    (N : ℕ) (ρ : ℝ) (w : MultiIndex (N + 1) m → ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) : Prop where
  weightBound :
    ∀ σ : MultiIndex (N + 1) m,
      σ ≠ zeroMultiIndex (N + 1) m →
        |w σ| ≤ ρ ^ (pairLeftSourceModel EX N f).degree σ
  raw :
    pairBonamiRawProductAvg PXY N f g =
      pairBonamiWeightedDiagonalRawProductForm EX EY N w f g
  smoothed :
    ∀ γ : ℝ,
      pairBonamiSmoothedProductAvg PXY PX PY N γ f g =
        pairBonamiWeightedDiagonalSmoothedProductForm EX EY N w γ f g

/--
The smoothing step of Lemma 6.1, in the product form used for Theorem 6.3: for `0 ≤ ρ < 1`,
`ε > 0` and `[0,1]`-valued `f`, `g` with a weighted diagonal product law, some `0 < γ < 1`
satisfies `PairBonamiProductSmoothingError`: smoothing both sides by `T_{1-γ}` changes the
correlated product by at most `ε / 2`.

This is the version needed after diagonalizing a finite correlated space:
singular-value products only need to be bounded by `ρ^degree`; they need not
equal the common weight `ρ^degree`.
-/
theorem exists_gamma_pairBonamiProductSmoothingError_of_weightedDiagonalProductLaw
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (PX : ℕ → FiniteProbabilityMass X)
    (PY : ℕ → FiniteProbabilityMass Y)
    (EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PX i) m)
    (EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PY i) m)
    {ρ ε : ℝ} (w : MultiIndex (N + 1) m → ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hε : 0 < ε)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (hfg : PairFunctionsMemIccLeftRight f g)
    (Hdiag : PairBonamiWeightedDiagonalProductLaw PXY PX PY EX EY N ρ w f g) :
    ∃ γ : ℝ,
      0 < γ ∧ γ < 1 ∧
        PairBonamiProductSmoothingError PXY PX PY N γ ε f g := by
  let Pmodel := pairLeftSourceModel EX N f
  let Qmodel := pairRightSourceModel EY N g
  let β : ℝ := min (ε / 4) (1 / 4)
  have hβ0 : 0 < β := by
    dsimp [β]
    exact lt_min (by positivity) (by norm_num)
  have hβnonneg : 0 ≤ β := hβ0.le
  have hβ1 : β ≤ 1 := by
    have hβquarter : β ≤ 1 / 4 := by
      dsimp [β]
      exact min_le_right _ _
    linarith
  have htwoβ_le : 2 * β ≤ ε / 2 := by
    have hβ_le_eps_quarter : β ≤ ε / 4 := by
      dsimp [β]
      exact min_le_left _ _
    linarith
  have hPvar : Pmodel.variance ≤ 1 := by
    have hquarter :
        Pmodel.variance ≤ 1 / 4 :=
      prefixCoefficientModel_variance_le_quarter_of_mem_Icc
        EX N f hfg.1
    linarith
  have hQvar : Qmodel.variance ≤ 1 := by
    have hquarter :
        Qmodel.variance ≤ 1 / 4 :=
      prefixCoefficientModel_variance_le_quarter_of_mem_Icc
        EY N g hfg.2
    linarith
  rcases
      MultilinearCoefficientModel.exists_nat_pow_le_of_lt_one
        hρ0 hρ1 hβ0 with
    ⟨D, hDpos, hρD⟩
  let θ : ℝ := 1 - β / (D : ℝ)
  have hθ :=
    MultilinearCoefficientModel.one_sub_smoothingTheta_pow_le
      (ε := β) (D := D) hβ0 hβ1 hDpos
  have hθ0 : 0 ≤ θ := hθ.1
  have hθlt : θ < 1 := hθ.2.1
  have hθle : θ ≤ 1 := hθ.2.2.1
  have hθD : 1 - θ ^ D ≤ β := hθ.2.2.2
  have hθpos : 0 < θ := by
    have hDreal : 0 < (D : ℝ) := Nat.cast_pos.mpr hDpos
    have hDone : (1 : ℝ) ≤ D := by
      exact_mod_cast (Nat.succ_le_of_lt hDpos)
    have hdiv_le_beta : β / (D : ℝ) ≤ β := by
      rw [div_le_iff₀ hDreal]
      nlinarith [mul_le_mul_of_nonneg_left hDone hβ0.le]
    have hβquarter : β ≤ 1 / 4 := by
      dsimp [β]
      exact min_le_right _ _
    dsimp [θ]
    linarith
  let γ : ℝ := 1 - θ
  have hγ0 : 0 < γ := by
    dsimp [γ]
    linarith
  have hγ1 : γ < 1 := by
    dsimp [γ]
    linarith
  have hnoise :
      |MultilinearCoefficientModel.diagonalCenteredBilinear Pmodel Qmodel w -
        MultilinearCoefficientModel.diagonalCenteredBilinear
          (Pmodel.noise (1 - γ)) (Qmodel.noise (1 - γ)) w|
        ≤ 2 * β := by
    have hγθ : 1 - γ = θ := by
      dsimp [γ]
      ring
    rw [hγθ]
    exact
      MultilinearCoefficientModel.abs_diagonalCenteredBilinear_sub_noise_noise_le_of_weightBound_cutoff
        Pmodel Qmodel w hβnonneg hρ0 hρ1.le hθ0 hθle hρD hθD
        hPvar hQvar Hdiag.weightBound
  refine ⟨γ, hγ0, hγ1, ?_⟩
  have hmain :
      |pairBonamiRawProductAvg PXY N f g -
        pairBonamiSmoothedProductAvg PXY PX PY N γ f g| ≤ ε / 2 := by
    calc
      |pairBonamiRawProductAvg PXY N f g -
          pairBonamiSmoothedProductAvg PXY PX PY N γ f g|
          =
        |pairBonamiWeightedDiagonalRawProductForm EX EY N w f g -
          pairBonamiWeightedDiagonalSmoothedProductForm EX EY N w γ f g| := by
            rw [Hdiag.raw, Hdiag.smoothed γ]
      _ =
        |MultilinearCoefficientModel.diagonalCenteredBilinear Pmodel Qmodel w -
          MultilinearCoefficientModel.diagonalCenteredBilinear
            (Pmodel.noise (1 - γ)) (Qmodel.noise (1 - γ)) w| := by
            simp [pairBonamiWeightedDiagonalRawProductForm,
              pairBonamiWeightedDiagonalSmoothedProductForm, pairBonamiMeanProduct,
              Pmodel, Qmodel]
      _ ≤ 2 * β := hnoise
      _ ≤ ε / 2 := htwoβ_le
  simpa [PairBonamiProductSmoothingError] using hmain

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
