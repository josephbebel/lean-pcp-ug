import Invariance.Mossel.MIST.Bonami.ScalarInputs
import Invariance.Mossel.Smoothing.Choice

/-!
# Bonami smoothing product error for MIST

This file proves the first analytic hypothesis of the finite Majority is Stablest (MIST)
statement: the product expectation changes little after the same Bonami smoothing is applied to
both functions.

The theorem is stated at the diagonal coefficient level. In the proof of Theorem 6.3 of Mossel,
*Gaussian bounds for noise correlation of functions*, the correlated source law is diagonalized by
the Efron–Stein/SVD basis, and the product expectation is the product of means plus `ρ^degree`
times matching nonconstant coefficients. Given that diagonal representation
(`BonamiDiagonalProductLaw`), the parameter choice of Lemma 6.1 of the paper gives the required
Bonami product-smoothing error with no further smoothing hypothesis.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω]
variable {m n : ℕ}

/-- The product expectation `E[f g]` under the source law, before smoothing. -/
def bonamiRawProductAvg
    (PR : ℕ → FiniteProbabilityMass Ω) (n : ℕ)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) : ℝ :=
  (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
    (fun x : NonemptyTensorPowerType Ω (n + 1) => f x * g x)

/-- Product expectation after smoothing both inputs by `T_{1-γ}`. -/
def bonamiSmoothedProductAvg
    (PR : ℕ → FiniteProbabilityMass Ω) (n : ℕ) (γ : ℝ)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) : ℝ :=
  (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
    (fun x : NonemptyTensorPowerType Ω (n + 1) =>
      bonamiSmoothedFirst PR γ f g x * bonamiSmoothedSecond PR γ f g x)

/-- The complete-source scalar coefficient model of `f`. -/
def bonamiSourceModel
    {PR : ℕ → FiniteProbabilityMass Ω}
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω (n + 1) → ℝ) :
    MultilinearCoefficientModel ((n + 1) + 1) m :=
  prefixCoefficientModel ER (n + 1) f

/-- Product of the two scalar means under the source product law. -/
def bonamiMeanProduct
    (PR : ℕ → FiniteProbabilityMass Ω) (n : ℕ)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) : ℝ :=
  (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg f *
    (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg g

/--
Diagonal coefficient form of the raw correlated product expectation: the product of means plus
`ρ^degree` times the products of matching nonconstant coefficients.

This is the finite coefficient expression obtained by diagonalizing the correlated source space
in the proof of Theorem 6.3 of Mossel's paper.
-/
def bonamiDiagonalRawProductForm
    {PR : ℕ → FiniteProbabilityMass Ω}
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (n : ℕ) (ρ : ℝ)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) : ℝ :=
  bonamiMeanProduct PR n f g +
    MultilinearCoefficientModel.correlatedDiagonalForm
      (bonamiSourceModel ER n f) (bonamiSourceModel ER n g) ρ

/--
Diagonal coefficient form after applying the same Bonami multiplier `1 - γ` to
both inputs.
-/
def bonamiDiagonalSmoothedProductForm
    {PR : ℕ → FiniteProbabilityMass Ω}
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (n : ℕ) (ρ γ : ℝ)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) : ℝ :=
  bonamiMeanProduct PR n f g +
    MultilinearCoefficientModel.correlatedDiagonalForm
      ((bonamiSourceModel ER n f).noise (1 - γ))
      ((bonamiSourceModel ER n g).noise (1 - γ)) ρ

/--
Diagonal representation of the source product and its Bonami-smoothed analogue: the raw product
expectation equals `bonamiDiagonalRawProductForm`, and for every `γ` the smoothed product
expectation equals `bonamiDiagonalSmoothedProductForm`.

This is the point where the diagonalization (SVD) of the correlated space enters the finite
complete-source statement.
-/
structure BonamiDiagonalProductLaw
    (PR : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (n : ℕ) (ρ : ℝ)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) : Prop where
  raw :
    bonamiRawProductAvg PR n f g =
      bonamiDiagonalRawProductForm ER n ρ f g
  smoothed :
    ∀ γ : ℝ,
      bonamiSmoothedProductAvg PR n γ f g =
        bonamiDiagonalSmoothedProductForm ER n ρ γ f g

/--
The smoothing step of the proof of Theorem 6.3 of Mossel's paper, in diagonal product form.

If the correlated source product has the diagonal coefficient form with parameter `ρ < 1`, then
there is a Bonami parameter `γ` for which the product-smoothing error field
`BonamiProductSmoothingError` of the finite MIST statement holds.
-/
theorem exists_gamma_bonamiProductSmoothingError_of_diagonalProductLaw
    (PR : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    {ρ ε : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hε : 0 < ε)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (hfg : PairFunctionsMemIcc f g)
    (Hdiag : BonamiDiagonalProductLaw PR ER n ρ f g) :
    ∃ γ : ℝ,
      0 < γ ∧ γ < 1 ∧
        BonamiProductSmoothingError PR n γ ε f g := by
  let Pmodel := bonamiSourceModel ER n f
  let Qmodel := bonamiSourceModel ER n g
  let β : ℝ := min (ε / 4) (1 / 4)
  have hβ0 : 0 < β := by
    dsimp [β]
    exact lt_min (by positivity) (by norm_num)
  have hβ1 : β ≤ 1 := by
    have hβquarter : β ≤ 1 / 4 := by
      dsimp [β]
      exact min_le_right _ _
    linarith
  have hβ_le_eps_quarter : β ≤ ε / 4 := by
    dsimp [β]
    exact min_le_left _ _
  have htwoβ_le : 2 * β ≤ ε / 2 := by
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
      |MultilinearCoefficientModel.correlatedDiagonalForm Pmodel Qmodel ρ -
        MultilinearCoefficientModel.correlatedDiagonalForm
          (Pmodel.noise (1 - γ)) (Qmodel.noise (1 - γ)) ρ|
        ≤ 2 * β := by
    have hcut :=
      MultilinearCoefficientModel.abs_correlated_sub_twoSidedSmoothed_le_of_cutoff_of_variance_le_one
        Pmodel Qmodel hρ0 hρ1.le hθ0 hθle hρD hθD hPvar hQvar
    have hγθ : 1 - γ = θ := by
      dsimp [γ]
      ring
    rw [hγθ]
    simpa [MultilinearCoefficientModel.twoSidedSmoothedCorrelatedDiagonalForm_eq_correlatedDiagonalForm_noise]
      using hcut
  refine ⟨γ, hγ0, hγ1, ?_⟩
  have hmain :
      |bonamiRawProductAvg PR n f g -
        bonamiSmoothedProductAvg PR n γ f g| ≤ ε / 2 := by
    calc
      |bonamiRawProductAvg PR n f g -
          bonamiSmoothedProductAvg PR n γ f g|
          =
        |bonamiDiagonalRawProductForm ER n ρ f g -
          bonamiDiagonalSmoothedProductForm ER n ρ γ f g| := by
            rw [Hdiag.raw, Hdiag.smoothed γ]
      _ =
        |MultilinearCoefficientModel.correlatedDiagonalForm Pmodel Qmodel ρ -
          MultilinearCoefficientModel.correlatedDiagonalForm
            (Pmodel.noise (1 - γ)) (Qmodel.noise (1 - γ)) ρ| := by
            simp [bonamiDiagonalRawProductForm,
              bonamiDiagonalSmoothedProductForm, bonamiMeanProduct,
              Pmodel, Qmodel]
      _ ≤ 2 * β := hnoise
      _ ≤ ε / 2 := htwoβ_le
  simpa [BonamiProductSmoothingError, bonamiRawProductAvg,
    bonamiSmoothedProductAvg] using hmain

/--
The common-cutoff MIST hypotheses without the product-smoothing field, which is proved from the
diagonal source-product law.
-/
structure BonamiMISTCommonInfluenceInputsNoSmoothing
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {ρ ε τ γ K cχUpper cζUpper cχLower cζLower : ℝ}
    (n : ℕ) (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) : Prop where
  targetUpper : BonamiTargetUpperRange PR PS ER ES n γ f g
  commonSmall :
    ScalarPairLowDegreeInfluenceAtDegreeBound ER n
      (bonamiMISTCommonInfluenceCutoff
        cχUpper cζUpper cχLower cζLower K τ)
      (τ / 2) f g
  clampedUpper : BonamiClampedUpperBound PR PS ER ES n ρ γ f g
  clampedLower : BonamiClampedLowerBound PR PS ER ES n ρ γ f g

/--
The MIST statement with the product-smoothing step proved from the diagonal representation of the
correlated product.

This is closer to Theorem 6.3 of Mossel's paper than
`exists_tauThreshold_twoFunctionTwoSided_of_bonamiSmoothing_commonInfluenceInputs`: for fixed
`ρ, ε`, the theorem first chooses a Bonami smoothing parameter `γ ∈ (0,1)`, proves the smoothing
error, and then asks only for the target-range, scalar low-influence, and clamped Borell
hypotheses at that `γ`.
-/
theorem exists_gamma_tauThreshold_twoFunctionTwoSided_of_diagonalProductLaw_commonInfluenceInputs
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {α ρ ε : ℝ}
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
    (Hdiag : BonamiDiagonalProductLaw PR ER n ρ f g) :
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
  rcases exists_gamma_bonamiProductSmoothingError_of_diagonalProductLaw
      PR ER hρ.1.le hρ.2 hε f g hfg Hdiag with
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
