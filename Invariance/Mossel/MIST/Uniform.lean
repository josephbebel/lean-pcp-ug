import Invariance.Mossel.MIST.OrderedHybridAvailability

/-!
# Uniform-prefix form of Mossel's MIST theorem

The ordered-hybrid proof of Theorem 6.3 (Majority is Stablest, MIST) of Mossel, *Gaussian bounds
for noise correlation of functions*, first gives the result for a fixed product prefix. This file
proves it in the paper's order of quantifiers: the low-influence threshold is chosen before the
product length is specified.
-/

namespace Invariance.Mossel

open MeasureTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {k : ℕ}

/--
Dimension-uniform fixed-cutoff Gaussian `ζ = trunc` power-law bound from a
smooth Gaussian `ζ` estimate with both the finite-source `λ²` term and an
explicit exponential high-degree tail.

This is the uniform-in-prefix version of
`exists_gaussianZetaMean_le_powerLaw_of_gaussianSmoothZetaMean_bound_with_lambda_sq_expTail_oneSix`.
The constant depends on the scalar analytic parameters and on the vector
dimension `k`, but not on the coefficient dimension or the prefix length.
-/
theorem exists_forall_dim_gaussianZetaMean_le_powerLaw_of_smooth_bound_expTail_oneSix
    {A K C₀ C₁ M : ℝ} (hA : 1 < A) (hK : Real.log A + 1 ≤ K)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n m : ℕ} (Q : VectorMultilinearCoefficientModel n m k) (γ τ : ℝ),
        0 < γ →
        γ < 1 →
        0 < τ →
        τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree (1 / 6) K τ
        (∀ lam : ℝ, 0 < lam →
          (Q.lowDegreePart d).gaussianSmoothZetaMean lam
            ≤ C₀ * lam ^ (2 : ℕ) +
              C₁ * A ^ d * ((1 / lam) * Real.sqrt τ) +
              M * Real.exp (-γ * d)) →
        (Q.lowDegreePart d).gaussianZetaMean ≤
          C * τ ^ ((1 / 6 : ℝ) * γ / K) := by
  let L : ℝ := 6 * (k : ℝ) + C₀ + C₁
  have hL : 0 ≤ L := by
    dsimp [L]
    positivity
  have hKpos : 0 < K := by
    have hlogA : 0 < Real.log A := Real.log_pos hA
    linarith
  rcases exp_neg_gamma_smoothedTruncationPowerDegree_le
      (K := K) (c := (1 / 6 : ℝ)) hKpos (by norm_num) with
    ⟨Ctail, hCtail, htail_power⟩
  let C : ℝ := L * A + M * Ctail + 1
  have hC : 0 < C := by
    have hApos : 0 < A := lt_trans zero_lt_one hA
    have hLA : 0 ≤ L * A := mul_nonneg hL hApos.le
    have hMC : 0 ≤ M * Ctail := mul_nonneg hM hCtail.le
    dsimp [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro n m Q γ τ hγ0 hγ1 hτ0 hτhalf d hsmooth
  let R : VectorMultilinearCoefficientModel n m k := Q.lowDegreePart d
  let lam : ℝ := τ ^ (1 / 6 : ℝ)
  have hlam : 0 < lam := by
    dsimp [lam]
    positivity
  have hlamsq : lam ^ (2 : ℕ) = τ ^ (1 / 3 : ℝ) := by
    dsimp [lam]
    exact FiniteProbabilityMass.rpow_one_six_sq hτ0
  have hlaminv : (1 / lam) * Real.sqrt τ = τ ^ (1 / 3 : ℝ) := by
    dsimp [lam]
    exact FiniteProbabilityMass.inv_rpow_one_six_mul_sqrt hτ0
  have happrox_abs :
      |R.gaussianZetaMean - R.gaussianSmoothZetaMean lam|
        ≤ 6 * (k : ℝ) * lam ^ (2 : ℕ) :=
    R.abs_gaussianZetaMean_sub_gaussianSmoothZetaMean_le hlam
  have happrox :
      R.gaussianZetaMean
        ≤ R.gaussianSmoothZetaMean lam + 6 * (k : ℝ) * lam ^ (2 : ℕ) := by
    have hle_abs :
        R.gaussianZetaMean - R.gaussianSmoothZetaMean lam
          ≤ |R.gaussianZetaMean - R.gaussianSmoothZetaMean lam| :=
      le_abs_self _
    linarith
  have hsmooth_lam :
      R.gaussianSmoothZetaMean lam
        ≤ C₀ * τ ^ (1 / 3 : ℝ) +
          C₁ * A ^ d * τ ^ (1 / 3 : ℝ) +
          M * Real.exp (-γ * d) := by
    have h := hsmooth lam hlam
    have hlaminv' : lam⁻¹ * Real.sqrt τ = τ ^ (1 / 3 : ℝ) := by
      simpa [one_div] using hlaminv
    simpa [R, hlamsq, hlaminv'] using h
  have hApow : 1 ≤ A ^ d :=
    FiniteProbabilityMass.one_le_pow_of_one_le (le_of_lt hA) d
  have hτpow : 0 ≤ τ ^ (1 / 3 : ℝ) :=
    FiniteProbabilityMass.rpow_one_third_nonneg hτ0
  have hscale_source :
      C₀ * τ ^ (1 / 3 : ℝ)
        ≤ C₀ * (A ^ d * τ ^ (1 / 3 : ℝ)) := by
    exact mul_le_mul_of_nonneg_left (by nlinarith) hC₀
  have hscale_approx :
      6 * (k : ℝ) * τ ^ (1 / 3 : ℝ)
        ≤ 6 * (k : ℝ) * (A ^ d * τ ^ (1 / 3 : ℝ)) := by
    have hnonneg : 0 ≤ 6 * (k : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left (by nlinarith) hnonneg
  have hraw :
      R.gaussianZetaMean
        ≤ L * (A ^ d * τ ^ (1 / 3 : ℝ)) +
          M * Real.exp (-γ * d) := by
    calc
      R.gaussianZetaMean
          ≤ R.gaussianSmoothZetaMean lam +
              6 * (k : ℝ) * lam ^ (2 : ℕ) := happrox
      _ ≤ C₀ * τ ^ (1 / 3 : ℝ) +
            C₁ * A ^ d * τ ^ (1 / 3 : ℝ) +
            M * Real.exp (-γ * d) +
            6 * (k : ℝ) * τ ^ (1 / 3 : ℝ) := by
            nlinarith
      _ ≤ C₀ * (A ^ d * τ ^ (1 / 3 : ℝ)) +
            C₁ * A ^ d * τ ^ (1 / 3 : ℝ) +
            M * Real.exp (-γ * d) +
            6 * (k : ℝ) * (A ^ d * τ ^ (1 / 3 : ℝ)) := by
            linarith
      _ = L * (A ^ d * τ ^ (1 / 3 : ℝ)) +
            M * Real.exp (-γ * d) := by
            dsimp [L]
            ring
  have hlow :
      A ^ d * τ ^ (1 / 3 : ℝ)
        ≤ A * τ ^ ((1 / 6 : ℝ) * γ / K) := by
    simpa [d] using
      lowDegreeError_smoothedTruncationPowerDegree_le
        (A := A) (K := K) hA hK γ τ hγ0 hγ1 hτ0 hτhalf
  have hscaled :
      L * (A ^ d * τ ^ (1 / 3 : ℝ))
        ≤ L * (A * τ ^ ((1 / 6 : ℝ) * γ / K)) :=
    mul_le_mul_of_nonneg_left hlow hL
  have htail :
      Real.exp (-γ * d) ≤
        Ctail * τ ^ ((1 / 6 : ℝ) * γ / K) := by
    simpa [d] using htail_power γ τ hγ0 hγ1 hτ0 hτhalf
  have hpow_nonneg : 0 ≤ τ ^ ((1 / 6 : ℝ) * γ / K) := by
    positivity
  calc
    R.gaussianZetaMean
        ≤ L * (A ^ d * τ ^ (1 / 3 : ℝ)) +
            M * Real.exp (-γ * d) := hraw
    _ ≤ L * (A * τ ^ ((1 / 6 : ℝ) * γ / K)) +
          M * (Ctail * τ ^ ((1 / 6 : ℝ) * γ / K)) := by
          nlinarith
    _ = (L * A + M * Ctail) * τ ^ ((1 / 6 : ℝ) * γ / K) := by
          ring
    _ ≤ C * τ ^ ((1 / 6 : ℝ) * γ / K) := by
          dsimp [C]
          nlinarith

end VectorMultilinearCoefficientModel

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m : ℕ}

/-- Exponential square absorption used in the MIST high-degree tail estimates. -/
theorem exp_sq_le_self_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    (Real.exp x) ^ (2 : ℕ) ≤ Real.exp x := by
  have h0 : 0 ≤ Real.exp x := (Real.exp_pos x).le
  have h1 : Real.exp x ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr hx
  nlinarith

/--
Uniform-prefix version of the post-SVD Bonami smoothing step in
Mossel's Lemma 6.1.

The chosen smoothing parameter depends only on `ρ` and `ε`, not on the product
length.
-/
theorem exists_gamma_forall_prefix_pairBonamiProductSmoothingError_of_finiteSVD
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    {ρ ε : ℝ}
    (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1)
    (hmax : ∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ)
    (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
      ∀ (N : ℕ) (f : NonemptyTensorPowerType X N → ℝ)
        (g : NonemptyTensorPowerType Y N → ℝ),
        PairFunctionsMemIccLeftRight f g →
          PairBonamiProductSmoothingError PXY
            (fun i : ℕ => marginalLeft (PXY i))
            (fun i : ℕ => marginalRight (PXY i))
            N γ ε f g := by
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
  refine ⟨γ, hγ0, hγ1, ?_⟩
  intro N f g hfg
  let EXsvd : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m :=
    fun i : ℕ =>
      (EX i).changeBasis (centeredPairSVDLeftMatrix (PXY i) (EX i) (EY i))
  let EYsvd : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m :=
    fun i : ℕ =>
      (EY i).changeBasis (centeredPairSVDRightMatrix (PXY i) (EX i) (EY i))
  let Pmodel := pairLeftSourceModel EXsvd N f
  let Qmodel := pairRightSourceModel EYsvd N g
  let W : MultiIndex (N + 1) m → ℝ :=
    pairTensorPrefixMultiIndexWeight
      (fun i : ℕ => centeredPairSVDWeight (PXY i) (EX i) (EY i)) N
  have Hlaw :
      PairBonamiWeightedDiagonalProductLaw PXY
        (fun i : ℕ => marginalLeft (PXY i))
        (fun i : ℕ => marginalRight (PXY i))
        EXsvd EYsvd
        N ρ W f g := by
    simpa [EXsvd, EYsvd, W] using
      pairBonamiWeightedDiagonalProductLaw_of_finiteSVD
        PXY EX EY hρ0 hmax f g
  have hPvar : Pmodel.variance ≤ 1 := by
    have hquarter :
        Pmodel.variance ≤ 1 / 4 :=
      prefixCoefficientModel_variance_le_quarter_of_mem_Icc
        EXsvd N f hfg.1
    linarith
  have hQvar : Qmodel.variance ≤ 1 := by
    have hquarter :
        Qmodel.variance ≤ 1 / 4 :=
      prefixCoefficientModel_variance_le_quarter_of_mem_Icc
        EYsvd N g hfg.2
    linarith
  have hnoise :
      |MultilinearCoefficientModel.diagonalCenteredBilinear Pmodel Qmodel W -
        MultilinearCoefficientModel.diagonalCenteredBilinear
          (Pmodel.noise (1 - γ)) (Qmodel.noise (1 - γ)) W|
        ≤ 2 * β := by
    have hγθ : 1 - γ = θ := by
      dsimp [γ]
      ring
    rw [hγθ]
    exact
      MultilinearCoefficientModel.abs_diagonalCenteredBilinear_sub_noise_noise_le_of_weightBound_cutoff
        Pmodel Qmodel W hβnonneg hρ0 hρ1.le hθ0 hθle hρD hθD
        hPvar hQvar Hlaw.weightBound
  have hmain :
      |pairBonamiRawProductAvg PXY N f g -
        pairBonamiSmoothedProductAvg PXY
          (fun i : ℕ => marginalLeft (PXY i))
          (fun i : ℕ => marginalRight (PXY i)) N γ f g| ≤ ε / 2 := by
    calc
      |pairBonamiRawProductAvg PXY N f g -
          pairBonamiSmoothedProductAvg PXY
            (fun i : ℕ => marginalLeft (PXY i))
            (fun i : ℕ => marginalRight (PXY i)) N γ f g|
          =
        |pairBonamiWeightedDiagonalRawProductForm
            EXsvd EYsvd
            N W f g -
          pairBonamiWeightedDiagonalSmoothedProductForm
            EXsvd EYsvd
            N W γ f g| := by
            rw [Hlaw.raw, Hlaw.smoothed γ]
      _ =
        |MultilinearCoefficientModel.diagonalCenteredBilinear Pmodel Qmodel W -
          MultilinearCoefficientModel.diagonalCenteredBilinear
            (Pmodel.noise (1 - γ)) (Qmodel.noise (1 - γ)) W| := by
            simp [pairBonamiWeightedDiagonalRawProductForm,
              pairBonamiWeightedDiagonalSmoothedProductForm, pairBonamiMeanProduct,
              Pmodel, Qmodel]
      _ ≤ 2 * β := hnoise
      _ ≤ ε / 2 := htwoβ_le
  simpa [PairBonamiProductSmoothingError] using hmain

/--
Uniform-prefix conclusion of Mossel's Theorem 6.3 in the finite correlated-space API: for every
product length `N` and all `[0,1]`-valued `f`, `g` whose low-degree influences (at the cutoff
determined by `α` and `τ`) are at most `τ`, the two-function MIST conclusion holds with
correlation `ρ` and error `ε`.

The conclusion is named so that the statement of the main theorem stays small enough for Lean to
elaborate without repeatedly expanding the dependent product types.
-/
def MistPaperUniformTwoFunctionConclusion
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (α ρ ε τ : ℝ) : Prop :=
  ∀ (N : ℕ) (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ),
    PairFunctionsMemIccLeftRight f g →
    MistPaperLowDegreeInfluence PXY EX EY N α τ f g →
    MistPaperTwoFunctionConclusion PXY N ρ ε f g

/--
Positive-correlation form of Mossel's Theorem 6.3, with
the paper order of quantifiers: the threshold `τ` is chosen before the product
length.

The proof uses the ordered mixed finite-to-Gaussian scalar hybrid argument.  The case `ρ = 0`
is `mossel_thm_MIST_paper_zero_uniformPrefix`; the analytic smoothing argument of
the paper is stated for `0 < ρ < 1`.
-/
theorem mossel_thm_MIST_paper_orderedHybrid_finiteAtom_pos_uniformPrefix
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {α ρ ε : ℝ}
    (hα0 : 0 < α)
    (hαhalf : α ≤ 1 / 2)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hε : 0 < ε)
    (hatom : ∀ i : ℕ,
      FiniteProbabilityMass.nonzeroAtomMassAtLeast (PXY i) α)
    (hmax : ∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
      MistPaperUniformTwoFunctionConclusion PXY EX EY α ρ ε τ := by
  have hatomH : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PXY i) α := by
    intro i ω hω
    exact hatom i ω hω
  have hatomLeft : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast
        (paperLeftMarginalSeq PXY i) α := by
    intro i
    simpa [paperLeftMarginalSeq] using
      FiniteProbabilityMass.marginalLeft_hypercontractivity_nonzeroAtomMassAtLeast
        (PXY i) (hatomH i)
  have hatomRight : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast
        (paperRightMarginalSeq PXY i) α := by
    intro i
    simpa [paperRightMarginalSeq] using
      FiniteProbabilityMass.marginalRight_hypercontractivity_nonzeroAtomMassAtLeast
        (PXY i) (hatomH i)
  rcases exists_gamma_forall_prefix_pairBonamiProductSmoothingError_of_finiteSVD
      PXY EX EY hρ.1.le hρ.2 hmax hε with
    ⟨γ, hγ0, hγ1, hsmoothAll⟩
  let A : ℝ := gaussianBlockZetaCjAbsorbBase α 1
  let K : ℝ := Real.log (1 / α)
  let B : ℝ := max 1 ((Real.log A + 1) / K)
  have hKpos : 0 < K := by
    dsimp [K]
    have hαlt1 : α < 1 := by linarith
    exact Real.log_pos (one_lt_one_div hα0 hαlt1)
  have hB1 : 1 ≤ B := by
    dsimp [B]
    exact le_max_left _ _
  have hBpos : 0 < B := by linarith
  have hA : 1 < A := by
    dsimp [A]
    exact one_lt_gaussianBlockZetaCjAbsorbBase α 1
  have hKbound : Real.log A + 1 ≤ B * K := by
    have hratio : (Real.log A + 1) / K ≤ B := by
      dsimp [B]
      exact le_max_right _ _
    rw [div_le_iff₀ hKpos] at hratio
    simpa [mul_comm] using hratio
  rcases
      VectorMultilinearCoefficientModel.exists_forall_dim_gaussianZetaMean_le_powerLaw_of_smooth_bound_expTail_oneSix
        (k := 2)
        (A := A) (K := B * K) (C₀ := 12) (C₁ := 2) (M := 2)
        hA hKbound (by norm_num) (by norm_num) (by norm_num) with
    ⟨Clow, hClow, hpowerLow⟩
  let c : ℝ := (1 / 6) / B
  have hc : 0 < c := by
    dsimp [c]
    positivity
  rcases exp_neg_gamma_smoothedTruncationPowerDegree_le
      (K := K) (c := c) hKpos hc with
    ⟨Ctail, hCtail, htail_bound⟩
  let C : ℝ := 2 * Clow + 2 * Ctail
  have hC : 0 < C := by
    dsimp [C]
    nlinarith
  let τ : ℝ := mistPaperDiagonalGaussianZetaTauThreshold α ε γ c C
  have hτspec :
      0 < τ ∧ τ < 1 / 2 ∧
        τ ≤ (((ε / 4) / C) ^ (Real.log (1 / α) / (c * γ))) ∧
        τ ≤ ((((ε / 16) ^ (2 : ℕ)) / C) ^
          (Real.log (1 / α) / (c * γ))) := by
    simpa [τ] using
      mistPaperDiagonalGaussianZetaTauThreshold_spec
        (α := α) (ε := ε) (γ := γ) (c := c) (C := C) hε hC
  refine ⟨τ, hτspec.1, hτspec.2.1, ?_⟩
  intro N f g hfg hInf
  let ζ : ℝ := C * τ ^ (c * γ / Real.log (1 / α))
  have hζlin : ζ ≤ ε / 4 := by
    dsimp [ζ]
    exact
      smoothedPowerLaw_error_le hc hC hγ0 hKpos
        (by positivity : 0 < ε / 4) hτspec.1.le hτspec.2.2.1
  have hζquad : ζ ≤ (ε / 16) ^ (2 : ℕ) := by
    dsimp [ζ]
    exact
      smoothedPowerLaw_error_le hc hC hγ0 hKpos
        (by positivity : 0 < (ε / 16) ^ (2 : ℕ))
        hτspec.1.le hτspec.2.2.2
  have htrunc :
      rectangularGaussianPairTargetTruncMean
          (gaussianCoefficientScalarTarget
            (pairSVDLeftChangedEnsembleSeq PXY EX EY) N
            (pairBonamiSmoothedLeft
              (fun i : ℕ => marginalLeft (PXY i)) N γ f))
          (gaussianCoefficientScalarTarget
            (pairSVDRightChangedEnsembleSeq PXY EX EY) N
            (pairBonamiSmoothedRight
              (fun i : ℕ => marginalRight (PXY i)) N γ g))
        ≤ ζ := by
    let dScaled := smoothedTruncationPowerDegree
      (1 / 6) (B * Real.log (1 / α)) τ
    let dPaper := smoothedTruncationPowerDegree c K τ
    have hd : dScaled = dPaper := by
      dsimp [dScaled, dPaper, c, K]
      exact smoothedTruncationPowerDegree_oneSix_mul_eq
        (B := B) (K := K) (τ := τ) hBpos
    let QL :=
      pairLeftSourceModel (pairSVDLeftChangedEnsembleSeq PXY EX EY) N
        (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f)
    let QR :=
      pairRightSourceModel (pairSVDRightChangedEnsembleSeq PXY EX EY) N
        (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g)
    let Q := mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g
    have hγ0le : 0 ≤ γ := hγ0.le
    have hγ1le : γ ≤ 1 := le_of_lt hγ1
    have hleft_small : ∀ i : Fin (N + 1), QL.lowDegreeInfluence dScaled i ≤ τ := by
      intro i
      simpa [QL, dScaled] using
        mistPaperLeftSVDChangedSmoothedModel_scaledOneSix_lowDegreeInfluence_le_of_mistPaper
          PXY EX EY hB1 hα0 hαhalf hτspec.1 hτspec.2.1 hγ0le hγ1le
          f g hInf i
    have hright_small : ∀ i : Fin (N + 1), QR.lowDegreeInfluence dScaled i ≤ τ := by
      intro i
      simpa [QR, dScaled] using
        mistPaperRightSVDChangedSmoothedModel_scaledOneSix_lowDegreeInfluence_le_of_mistPaper
          PXY EX EY hB1 hα0 hαhalf hτspec.1 hτspec.2.1 hγ0le hγ1le
          f g hInf i
    have hleft_var : QL.lowDegreeVariance dScaled ≤ 1 := by
      have hquarter :
          QL.lowDegreeVariance dScaled ≤ 1 / 4 := by
        simpa [QL, dScaled] using
          mistPaperLeftSVDChangedSmoothedModel_lowDegreeVariance_le_quarter_of_mem_Icc
            PXY EX EY hγ0le hγ1le f g hfg dScaled
      linarith
    have hright_var : QR.lowDegreeVariance dScaled ≤ 1 := by
      have hquarter :
          QR.lowDegreeVariance dScaled ≤ 1 / 4 := by
        simpa [QR, dScaled] using
          mistPaperRightSVDChangedSmoothedModel_lowDegreeVariance_le_quarter_of_mem_Icc
            PXY EX EY hγ0le hγ1le f g hfg dScaled
      linarith
    have hsmoothQ :
        ∀ lam : ℝ, 0 < lam →
          (Q.lowDegreePart dScaled).gaussianSmoothZetaMean lam
            ≤ 12 * lam ^ (2 : ℕ) +
              2 * A ^ dScaled * ((1 / lam) * Real.sqrt τ) +
              2 * Real.exp (-γ * dScaled) := by
      intro lam hlam
      have hhybrid :
          MistPaperMarginalScalarLowSourceHybridAvailability PXY EX EY N α :=
        mistPaperMarginalScalarLowSourceHybridAvailability_orderedMixed
          PXY EX EY hα0 hatomLeft hatomRight
      rcases hhybrid γ hγ0 hγ1 B hB1 τ hτspec.1 hτspec.2.1
          f g hfg hInf lam hlam with
        ⟨⟨Hleft, Hright⟩⟩
      let leftSource :=
        mistPaperLeftLowDegreeSourceScalarSmoothZetaMean
          PXY EX EY N γ f dScaled lam
      let rightSource :=
        mistPaperRightLowDegreeSourceScalarSmoothZetaMean
          PXY EX EY N γ g dScaled lam
      let leftTarget :=
        mistPaperLeftLowDegreeGaussianSmoothZetaMean
          PXY EX EY N γ f dScaled lam
      let rightTarget :=
        mistPaperRightLowDegreeGaussianSmoothZetaMean
          PXY EX EY N γ g dScaled lam
      let budget : ℝ := A ^ dScaled * ((1 / lam) * Real.sqrt τ)
      have hleft_hyb_abs : |leftTarget - leftSource| ≤ budget := by
        simpa [leftTarget, leftSource, budget, A, QL, dScaled] using
          Hleft.abs_target_sub_source_le_absorbBase_pow
            hlam hleft_small hleft_var
      have hright_hyb_abs : |rightTarget - rightSource| ≤ budget := by
        simpa [rightTarget, rightSource, budget, A, QR, dScaled] using
          Hright.abs_target_sub_source_le_absorbBase_pow
            hlam hright_small hright_var
      have hleft_hyb : leftTarget ≤ leftSource + budget := by
        have hle : leftTarget - leftSource ≤ |leftTarget - leftSource| :=
          le_abs_self _
        linarith
      have hright_hyb : rightTarget ≤ rightSource + budget := by
        have hle : rightTarget - rightSource ≤ |rightTarget - rightSource| :=
          le_abs_self _
        linarith
      have hleft_source :
          leftSource ≤
            6 * lam ^ (2 : ℕ) + (Real.exp (-γ * dScaled)) ^ (2 : ℕ) := by
        simpa [leftSource, dScaled] using
          mistPaperLeftLowDegreeSourceScalarSmoothZetaMean_le_six_lam_sq_add_expTail
            PXY EX EY hγ0le hγ1le f g hfg dScaled hlam
      have hright_source :
          rightSource ≤
            6 * lam ^ (2 : ℕ) + (Real.exp (-γ * dScaled)) ^ (2 : ℕ) := by
        simpa [rightSource, dScaled] using
          mistPaperRightLowDegreeSourceScalarSmoothZetaMean_le_six_lam_sq_add_expTail
            PXY EX EY hγ0le hγ1le f g hfg dScaled hlam
      have hexp_sq :
          (Real.exp (-γ * dScaled)) ^ (2 : ℕ)
            ≤ Real.exp (-γ * dScaled) := by
        exact exp_sq_le_self_of_nonpos (by
          have hd_nonneg : (0 : ℝ) ≤ dScaled := by
            exact_mod_cast Nat.zero_le dScaled
          nlinarith
        )
      have htarget_split :
          (Q.lowDegreePart dScaled).gaussianSmoothZetaMean lam =
            leftTarget + rightTarget := by
        simpa [Q, leftTarget, rightTarget, dScaled] using
          mistPaperSVDChangedLowDegreeGaussianSmoothZetaMean_eq_scalar_sum
            PXY EX EY γ f g dScaled hlam
      calc
        (Q.lowDegreePart dScaled).gaussianSmoothZetaMean lam
            = leftTarget + rightTarget := htarget_split
        _ ≤ (leftSource + budget) + (rightSource + budget) := by
            linarith
        _ ≤
            (6 * lam ^ (2 : ℕ) + (Real.exp (-γ * dScaled)) ^ (2 : ℕ) + budget) +
            (6 * lam ^ (2 : ℕ) + (Real.exp (-γ * dScaled)) ^ (2 : ℕ) + budget) := by
            linarith
        _ ≤ 12 * lam ^ (2 : ℕ) + 2 * budget +
            2 * Real.exp (-γ * dScaled) := by
            nlinarith
        _ = 12 * lam ^ (2 : ℕ) +
            2 * A ^ dScaled * ((1 / lam) * Real.sqrt τ) +
            2 * Real.exp (-γ * dScaled) := by
            dsimp [budget]
            ring
    have hpower_scaled :=
      hpowerLow Q γ τ hγ0 hγ1 hτspec.1 hτspec.2.1 hsmoothQ
    have hexp :
        (1 / 6 : ℝ) * γ / (B * K) =
          c * γ / K := by
      dsimp [c]
      exact oneSix_div_mul_exponent_eq
        (B := B) (K := K) (γ := γ) hBpos
    have hlowτ :
        mistPaperSVDChangedLowDegreeGaussianZetaMean PXY EX EY γ f g dPaper
          ≤ Clow * τ ^ (c * γ / Real.log (1 / α)) := by
      change
        (Q.lowDegreePart dPaper).gaussianZetaMean
          ≤ Clow * τ ^ (c * γ / Real.log (1 / α))
      rw [← hd]
      dsimp [K] at hexp
      rw [← hexp]
      simpa [Q, dScaled, K, VectorMultilinearCoefficientModel.gaussianZetaMean]
        using hpower_scaled
    have hfull :=
      mistPaperSVDChangedGaussianZetaMean_le_two_lowDegree_add_two_expTail
        PXY EX EY hγ0.le (le_of_lt hγ1) f g hfg dPaper
    have htail_exp :
        Real.exp (-γ * dPaper) ≤
          Ctail * τ ^ (c * γ / Real.log (1 / α)) := by
      simpa [dPaper, K] using
        htail_bound γ τ hγ0 hγ1 hτspec.1 hτspec.2.1
    have htail_sq :
        (Real.exp (-γ * dPaper)) ^ (2 : ℕ) ≤
          Ctail * τ ^ (c * γ / Real.log (1 / α)) := by
      have hsquare_le : (Real.exp (-γ * dPaper)) ^ (2 : ℕ) ≤ Real.exp (-γ * dPaper) := by
        exact exp_sq_le_self_of_nonpos (by
          have hd_nonneg : (0 : ℝ) ≤ dPaper := Nat.cast_nonneg dPaper
          nlinarith)
      exact hsquare_le.trans htail_exp
    have hvec :
        mistPaperSVDChangedGaussianZetaMean PXY EX EY γ f g
          ≤ C * τ ^ (c * γ / Real.log (1 / α)) := by
      dsimp [C]
      nlinarith
    rw [← mistPaperSVDChangedGaussianZetaMean_eq_rectangularTruncMean
      PXY EX EY γ f g]
    simpa [ζ] using hvec
  exact
    pairTwoFunctionTwoSided_of_finiteSVD_fixedGamma_and_diagonalGaussianCoefficientSmallTrunc
      PXY EX EY hρ hmax hε hγ0 hγ1 f g hfg
      (hsmoothAll N f g hfg) hζlin hζquad htrunc

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
