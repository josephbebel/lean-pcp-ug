import Invariance.Mossel.MIST.Bonami.ScalarInputs
import Invariance.Mossel.Smoothing.Choice
import Invariance.Mossel.Tensorization.Prefix

/-!
# Left/right Bonami smoothing for Mossel's MIST theorem

`Invariance.Mossel.MIST.Bonami.SmoothingProduct` proves the smoothing-error step for a single
complete source alphabet. Theorem 6.3 (Majority Is Stablest, MIST) of Mossel, *Gaussian bounds for
noise correlation of functions*, is stated for correlated spaces with a left alphabet and a right
alphabet. This file proves the left/right version: the raw product expectation is taken under a
finite prefix of joint laws, while the two Bonami smoothings use the left and right marginal
source bases separately.

The main theorem is stated in terms of diagonal coefficients. It says that once the left/right
correlated product law has the diagonal SVD form, the parameter choice of Lemma 6.1 gives a Bonami
parameter `0 < γ < 1` with product-smoothing error at most `ε / 2`, with no separate smoothing
hypothesis.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m N : ℕ}

/-- The left function `f` and the right function `g` both take values in `[0, 1]`. -/
def PairFunctionsMemIccLeftRight
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) : Prop :=
  (∀ x : NonemptyTensorPowerType X N, 0 ≤ f x ∧ f x ≤ 1) ∧
    ∀ y : NonemptyTensorPowerType Y N, 0 ≤ g y ∧ g y ≤ 1

/-- Bonami smoothing of the left endpoint by `T_{1-γ}`. -/
def pairBonamiSmoothedLeft
    (PX : ℕ → FiniteProbabilityMass X) (N : ℕ) (γ : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ) :
    NonemptyTensorPowerType X N → ℝ :=
  FiniteProbabilityMass.tensorPrefixOp
    (fun i : ℕ => FiniteProbabilityMass.bonamiNoiseOperator (PX i) (1 - γ))
    N f

/-- Bonami smoothing of the right endpoint by `T_{1-γ}`. -/
def pairBonamiSmoothedRight
    (PY : ℕ → FiniteProbabilityMass Y) (N : ℕ) (γ : ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) :
    NonemptyTensorPowerType Y N → ℝ :=
  FiniteProbabilityMass.tensorPrefixOp
    (fun i : ℕ => FiniteProbabilityMass.bonamiNoiseOperator (PY i) (1 - γ))
    N g

/-- Raw left/right source product expectation under a prefix of joint laws. -/
def pairBonamiRawProductAvg
    (PXY : ℕ → FiniteProbabilityMass (X × Y)) (N : ℕ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) : ℝ :=
  FiniteProbabilityMass.pairAvg
    (FiniteProbabilityMass.pairTensorPrefixMass PXY N) f g

/-- Product expectation after smoothing the left and right endpoints. -/
def pairBonamiSmoothedProductAvg
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (PX : ℕ → FiniteProbabilityMass X)
    (PY : ℕ → FiniteProbabilityMass Y)
    (N : ℕ) (γ : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) : ℝ :=
  FiniteProbabilityMass.pairAvg
    (FiniteProbabilityMass.pairTensorPrefixMass PXY N)
    (pairBonamiSmoothedLeft PX N γ f)
    (pairBonamiSmoothedRight PY N γ g)

/-- Complete-source coefficient model for the left endpoint. -/
def pairLeftSourceModel
    {PX : ℕ → FiniteProbabilityMass X}
    (EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PX i) m)
    (N : ℕ) (f : NonemptyTensorPowerType X N → ℝ) :
    MultilinearCoefficientModel (N + 1) m :=
  prefixCoefficientModel EX N f

/-- Complete-source coefficient model for the right endpoint. -/
def pairRightSourceModel
    {PY : ℕ → FiniteProbabilityMass Y}
    (EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PY i) m)
    (N : ℕ) (g : NonemptyTensorPowerType Y N → ℝ) :
    MultilinearCoefficientModel (N + 1) m :=
  prefixCoefficientModel EY N g

/-- Product of left and right means under the marginal source laws. -/
def pairBonamiMeanProduct
    (PX : ℕ → FiniteProbabilityMass X)
    (PY : ℕ → FiniteProbabilityMass Y)
    (N : ℕ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) : ℝ :=
  (FiniteProbabilityMass.tensorPrefixMass PX N).avg f *
    (FiniteProbabilityMass.tensorPrefixMass PY N).avg g

/--
The diagonal coefficient form of a left/right correlated product expectation: the product of the
means plus `correlatedDiagonalForm` of the left and right source coefficient models with
parameter `ρ`.
-/
def pairBonamiDiagonalRawProductForm
    {PX : ℕ → FiniteProbabilityMass X}
    {PY : ℕ → FiniteProbabilityMass Y}
    (EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PX i) m)
    (EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PY i) m)
    (N : ℕ) (ρ : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) : ℝ :=
  pairBonamiMeanProduct PX PY N f g +
    MultilinearCoefficientModel.correlatedDiagonalForm
      (pairLeftSourceModel EX N f) (pairRightSourceModel EY N g) ρ

/--
The diagonal coefficient form after Bonami smoothing both sides: as
`pairBonamiDiagonalRawProductForm`, with both coefficient models replaced by their noise images
with parameter `1 - γ`.
-/
def pairBonamiDiagonalSmoothedProductForm
    {PX : ℕ → FiniteProbabilityMass X}
    {PY : ℕ → FiniteProbabilityMass Y}
    (EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PX i) m)
    (EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PY i) m)
    (N : ℕ) (ρ γ : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) : ℝ :=
  pairBonamiMeanProduct PX PY N f g +
    MultilinearCoefficientModel.correlatedDiagonalForm
      ((pairLeftSourceModel EX N f).noise (1 - γ))
      ((pairRightSourceModel EY N g).noise (1 - γ)) ρ

/-- The product-smoothing error bound for the left/right source pair: the raw product expectation
and the Bonami-smoothed product expectation differ by at most `ε / 2`. -/
def PairBonamiProductSmoothingError
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (PX : ℕ → FiniteProbabilityMass X)
    (PY : ℕ → FiniteProbabilityMass Y)
    (N : ℕ) (γ ε : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) : Prop :=
  |pairBonamiRawProductAvg PXY N f g -
    pairBonamiSmoothedProductAvg PXY PX PY N γ f g| ≤ ε / 2

/--
The raw left/right source product, and every Bonami-smoothed left/right source product, equal
their diagonal coefficient forms with parameter `ρ`.

In the proof of Theorem 6.3 this is supplied by the SVD/Efron-Stein diagonalization: the
correlated spaces are put into matching left and right orthonormal coordinate bases, possibly
after padding the smaller side.
-/
structure PairBonamiDiagonalProductLaw
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (PX : ℕ → FiniteProbabilityMass X)
    (PY : ℕ → FiniteProbabilityMass Y)
    (EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PX i) m)
    (EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PY i) m)
    (N : ℕ) (ρ : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) : Prop where
  raw :
    pairBonamiRawProductAvg PXY N f g =
      pairBonamiDiagonalRawProductForm EX EY N ρ f g
  smoothed :
    ∀ γ : ℝ,
      pairBonamiSmoothedProductAvg PXY PX PY N γ f g =
        pairBonamiDiagonalSmoothedProductForm EX EY N ρ γ f g

/--
The smoothing step of Mossel's Theorem 6.3 for left/right correlated spaces.

Once the joint product expectation has the diagonal SVD form `PairBonamiDiagonalProductLaw` with
parameter `ρ < 1`, choosing the Bonami parameter by Lemma 6.1 makes the product-smoothing error at
most `ε / 2`.
-/
theorem exists_gamma_pairBonamiProductSmoothingError_of_diagonalProductLaw
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (PX : ℕ → FiniteProbabilityMass X)
    (PY : ℕ → FiniteProbabilityMass Y)
    (EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PX i) m)
    (EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PY i) m)
    {ρ ε : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hε : 0 < ε)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (hfg : PairFunctionsMemIccLeftRight f g)
    (Hdiag : PairBonamiDiagonalProductLaw PXY PX PY EX EY N ρ f g) :
    ∃ γ : ℝ,
      0 < γ ∧ γ < 1 ∧
        PairBonamiProductSmoothingError PXY PX PY N γ ε f g := by
  let Pmodel := pairLeftSourceModel EX N f
  let Qmodel := pairRightSourceModel EY N g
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
    simp [MultilinearCoefficientModel.twoSidedSmoothedCorrelatedDiagonalForm_eq_correlatedDiagonalForm_noise]
      at hcut
    exact hcut
  refine ⟨γ, hγ0, hγ1, ?_⟩
  have hmain :
      |pairBonamiRawProductAvg PXY N f g -
        pairBonamiSmoothedProductAvg PXY PX PY N γ f g| ≤ ε / 2 := by
    calc
      |pairBonamiRawProductAvg PXY N f g -
          pairBonamiSmoothedProductAvg PXY PX PY N γ f g|
          =
        |pairBonamiDiagonalRawProductForm EX EY N ρ f g -
          pairBonamiDiagonalSmoothedProductForm EX EY N ρ γ f g| := by
            rw [Hdiag.raw, Hdiag.smoothed γ]
      _ =
        |MultilinearCoefficientModel.correlatedDiagonalForm Pmodel Qmodel ρ -
          MultilinearCoefficientModel.correlatedDiagonalForm
            (Pmodel.noise (1 - γ)) (Qmodel.noise (1 - γ)) ρ| := by
            simp [pairBonamiDiagonalRawProductForm,
              pairBonamiDiagonalSmoothedProductForm, pairBonamiMeanProduct,
              Pmodel, Qmodel]
      _ ≤ 2 * β := hnoise
      _ ≤ ε / 2 := htwoβ_le
  simpa [PairBonamiProductSmoothingError] using hmain

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
