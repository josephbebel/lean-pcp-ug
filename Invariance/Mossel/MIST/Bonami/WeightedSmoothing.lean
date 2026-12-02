import Invariance.Mossel.MIST.Bonami.SmoothingProduct
import Invariance.Mossel.MIST.Pair.WeightedSmoothing

/-!
# Weighted Bonami smoothing for the complete-source MIST statement

`Invariance.Mossel.MIST.Bonami.SmoothingProduct` proves the product-smoothing step when the
diagonal coefficient multiplier is exactly `ρ^degree`. The SVD step in the proof of Theorem 6.3
of Mossel, *Gaussian bounds for noise correlation of functions*, gives the more general weighted
form: each nonconstant coefficient has a signed diagonal multiplier of absolute value at most
`ρ^degree`.

This file proves the complete-source version of that weighted smoothing step and combines it with
the Bonami-smoothed MIST statement.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω]
variable {m n : ℕ}

/-- Weighted diagonal coefficient form for the raw complete-source product. -/
def bonamiWeightedDiagonalRawProductForm
    {PR : ℕ → FiniteProbabilityMass Ω}
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (n : ℕ) (w : MultiIndex ((n + 1) + 1) m → ℝ)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) : ℝ :=
  bonamiMeanProduct PR n f g +
    MultilinearCoefficientModel.diagonalCenteredBilinear
      (bonamiSourceModel ER n f) (bonamiSourceModel ER n g) w

/--
Weighted diagonal coefficient form after applying the same Bonami smoothing
`T_{1-γ}` to both complete-source inputs.
-/
def bonamiWeightedDiagonalSmoothedProductForm
    {PR : ℕ → FiniteProbabilityMass Ω}
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (n : ℕ) (w : MultiIndex ((n + 1) + 1) m → ℝ) (γ : ℝ)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) : ℝ :=
  bonamiMeanProduct PR n f g +
    MultilinearCoefficientModel.diagonalCenteredBilinear
      ((bonamiSourceModel ER n f).noise (1 - γ))
      ((bonamiSourceModel ER n g).noise (1 - γ)) w

/--
Weighted diagonal representation of the complete-source product law, with multipliers `w`
satisfying `|w σ| ≤ ρ^{deg σ}` for every nonconstant multi-index `σ`.

This is the finite coefficient form of the SVD/maximal-correlation step in the proof of
Theorem 6.3 of Mossel's paper: the raw product and every smoothed product are represented by the
same diagonal multiplier family.
-/
structure BonamiWeightedDiagonalProductLaw
    (PR : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (n : ℕ) (ρ : ℝ) (w : MultiIndex ((n + 1) + 1) m → ℝ)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) : Prop where
  weightBound :
    ∀ σ : MultiIndex ((n + 1) + 1) m,
      σ ≠ zeroMultiIndex ((n + 1) + 1) m →
        |w σ| ≤ ρ ^ (bonamiSourceModel ER n f).degree σ
  raw :
    bonamiRawProductAvg PR n f g =
      bonamiWeightedDiagonalRawProductForm ER n w f g
  smoothed :
    ∀ γ : ℝ,
      bonamiSmoothedProductAvg PR n γ f g =
        bonamiWeightedDiagonalSmoothedProductForm ER n w γ f g

/--
Weighted form of Lemma 6.1 of Mossel's paper for the complete-source MIST product: there is a
Bonami parameter `γ` with the required product-smoothing error.

The proof is the same cutoff argument as in the exact `ρ^degree` diagonal case, with the weighted
bilinear estimate `abs_diagonalCenteredBilinear_sub_noise_noise_le_of_weightBound_cutoff`.
-/
theorem exists_gamma_bonamiProductSmoothingError_of_weightedDiagonalProductLaw
    (PR : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    {ρ ε : ℝ} (w : MultiIndex ((n + 1) + 1) m → ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hε : 0 < ε)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (hfg : PairFunctionsMemIcc f g)
    (Hdiag : BonamiWeightedDiagonalProductLaw PR ER n ρ w f g) :
    ∃ γ : ℝ,
      0 < γ ∧ γ < 1 ∧
        BonamiProductSmoothingError PR n γ ε f g := by
  let Pmodel := bonamiSourceModel ER n f
  let Qmodel := bonamiSourceModel ER n g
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
        ER (n + 1) f hfg.1
    linarith
  have hQvar : Qmodel.variance ≤ 1 := by
    have hquarter :
        Qmodel.variance ≤ 1 / 4 :=
      prefixCoefficientModel_variance_le_quarter_of_mem_Icc
        ER (n + 1) g hfg.2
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
      |bonamiRawProductAvg PR n f g -
        bonamiSmoothedProductAvg PR n γ f g| ≤ ε / 2 := by
    calc
      |bonamiRawProductAvg PR n f g -
          bonamiSmoothedProductAvg PR n γ f g|
          =
        |bonamiWeightedDiagonalRawProductForm ER n w f g -
          bonamiWeightedDiagonalSmoothedProductForm ER n w γ f g| := by
            rw [Hdiag.raw, Hdiag.smoothed γ]
      _ =
        |MultilinearCoefficientModel.diagonalCenteredBilinear Pmodel Qmodel w -
          MultilinearCoefficientModel.diagonalCenteredBilinear
            (Pmodel.noise (1 - γ)) (Qmodel.noise (1 - γ)) w| := by
            simp [bonamiWeightedDiagonalRawProductForm,
              bonamiWeightedDiagonalSmoothedProductForm, bonamiMeanProduct,
              Pmodel, Qmodel]
      _ ≤ 2 * β := hnoise
      _ ≤ ε / 2 := htwoβ_le
  change
    |bonamiRawProductAvg PR n f g -
      bonamiSmoothedProductAvg PR n γ f g| ≤ ε / 2
  exact hmain

/--
The MIST statement with the product-smoothing step proved from the weighted diagonal SVD product
representation.

Once the smoothing error is proved, the remaining hypotheses are those of the common-influence
Bonami statement: target range, scalar low-degree influence at one common cutoff, and the two
clamped Borell target bounds.
-/
theorem exists_gamma_tauThreshold_twoFunctionTwoSided_of_weightedDiagonalProductLaw_commonInfluenceInputs
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {α ρ ε : ℝ} (w : MultiIndex ((n + 1) + 1) m → ℝ)
    (hatomR : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PR i) α)
    (hatomS : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PS i) α)
    (hmatch : ∀ i : Fin ((n + 1) + 1),
      DegreeTwoMomentMatch (PR i) (PS i)
        ((sequenceEnsemble ER i).basis)
        (ES i).basis)
    (hα0 : 0 < α)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hε : 0 < ε)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (hfg : PairFunctionsMemIcc f g)
    (Hdiag : BonamiWeightedDiagonalProductLaw PR ER n ρ w f g) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
      ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K →
        ∃ cχUpper CχUpper cζUpper CζUpper : ℝ,
        ∃ cχLower CχLower cζLower CζLower : ℝ,
          0 < cχUpper ∧ 0 < CχUpper ∧
          0 < cζUpper ∧ 0 < CζUpper ∧
          0 < cχLower ∧ 0 < CχLower ∧
          0 < cζLower ∧ 0 < CζLower ∧
          (0 < K →
            ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 / 2 ∧
              ∀ τ : ℝ,
                0 < τ →
                τ ≤ τ₀ →
                BonamiMISTCommonInfluenceInputsNoSmoothing PR PS ER ES
                  (ρ := ρ) (ε := ε) (τ := τ) (γ := γ) (K := K)
                  (cχUpper := cχUpper) (cζUpper := cζUpper)
                  (cχLower := cχLower) (cζLower := cζLower)
                  n f g →
                CompleteSourceMISTTwoFunctionConclusion PR ρ ε f g) := by
  rcases exists_gamma_bonamiProductSmoothingError_of_weightedDiagonalProductLaw
      PR ER w hρ.1.le hρ.2 hε f g hfg Hdiag with
    ⟨γ, hγ0, hγ1, hsmoothProduct⟩
  refine ⟨γ, hγ0, hγ1, ?_⟩
  rcases exists_tauThreshold_twoFunctionTwoSided_of_bonamiSmoothing_commonInfluenceInputs
      PR PS ER ES hatomR hatomS hmatch hα0 hγ0 hγ1 f g hfg with
    ⟨K₀, hK₀⟩
  refine ⟨K₀, ?_⟩
  intro K hK
  rcases hK₀ K hK with
    ⟨cχUpper, CχUpper, cζUpper, CζUpper,
      cχLower, CχLower, cζLower, CζLower,
      hcχUpper, hCχUpper, hcζUpper, hCζUpper,
      hcχLower, hCχLower, hcζLower, hCζLower, hcore⟩
  refine
    ⟨cχUpper, CχUpper, cζUpper, CζUpper,
      cχLower, CχLower, cζLower, CζLower,
      hcχUpper, hCχUpper, hcζUpper, hCζUpper,
      hcχLower, hCχLower, hcζLower, hCζLower, ?_⟩
  intro hKpos
  rcases hcore ρ ε hρ hε hKpos with ⟨τ₀, hτ₀, hτ₀half, hτcore⟩
  refine ⟨τ₀, hτ₀, hτ₀half, ?_⟩
  intro τ hτ hτle H
  exact hτcore τ hτ hτle
    { smoothingProduct := hsmoothProduct
      targetUpper := H.targetUpper
      commonSmall := H.commonSmall
      clampedUpper := H.clampedUpper
      clampedLower := H.clampedLower }

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
