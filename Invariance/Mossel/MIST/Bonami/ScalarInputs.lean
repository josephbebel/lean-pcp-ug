import Invariance.Mossel.Multilinear.HighInfluenceSet
import Invariance.Mossel.MIST.Bonami.ComplementCoefficients

/-!
# Scalar influence hypotheses for the Bonami-smoothed MIST statement

This file restates the finite complete-source form of the Majority is Stablest theorem (MIST,
Theorem 6.3 of Mossel, *Gaussian bounds for noise correlation of functions*) with hypotheses
closer to the printed ones: scalar low-degree influence bounds on `f` and `g`. The vector-pair
low-influence fields and the unit-variance field required by the smoothed theorem are derived
here.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω]
variable {m n : ℕ}

/--
Parseval identifies the coefficient-level variance of the complete-source
expansion with the ordinary finite variance of the source function.
-/
theorem prefixCoefficientModel_variance_eq_finiteVariance
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (N : ℕ) (f : NonemptyTensorPowerType Ω N → ℝ) :
    (prefixCoefficientModel ER N f).variance =
      FiniteProbabilityMass.variance
        (FiniteProbabilityMass.tensorPrefixMass Pseq N) f := by
  let Q := prefixCoefficientModel ER N f
  let pmass := FiniteProbabilityMass.tensorPrefixMass Pseq N
  let Esource := sequenceEnsemble ER
  have heval : Q.tensorPrefixEval Pseq Esource = f := by
    simpa [Q, Esource] using tensorPrefixEval_prefixCoefficientModel ER N f
  have hsecond :
      FiniteProbabilityMass.secondMoment pmass f = Q.secondMomentCoeff := by
    rw [← heval]
    simpa [pmass, Q, Esource] using
      Q.secondMoment_tensorPrefixEval_eq_secondMomentCoeff Pseq Esource
  have hmean : pmass.avg f = Q.meanCoeff := by
    rw [← heval]
    simpa [pmass, Q, Esource] using
      Q.avg_tensorPrefixEval_eq_meanCoeff Pseq Esource
  have hid := Q.secondMomentCoeff_eq_meanCoeff_sq_add_variance
  change Q.variance = pmass.secondMoment f - pmass.avg f ^ (2 : ℕ)
  rw [hsecond, hmean, hid]
  ring

/--
The complete-source coefficient variance of a `[0,1]`-valued scalar function
is at most `1/4`.
-/
theorem prefixCoefficientModel_variance_le_quarter_of_mem_Icc
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (N : ℕ) (f : NonemptyTensorPowerType Ω N → ℝ)
    (hf : ∀ x : NonemptyTensorPowerType Ω N, 0 ≤ f x ∧ f x ≤ 1) :
    (prefixCoefficientModel ER N f).variance ≤ 1 / 4 := by
  let pmass := FiniteProbabilityMass.tensorPrefixMass Pseq N
  have hvar_eq := prefixCoefficientModel_variance_eq_finiteVariance ER N f
  have hbd :
      FiniteProbabilityMass.variance pmass f
        ≤ (pmass.avg f - 0) * (1 - pmass.avg f) := by
    exact FiniteProbabilityMass.variance_le_range_product
      pmass f (lo := 0) (hi := 1) (fun x => (hf x).1) (fun x => (hf x).2)
  have havg : 0 ≤ pmass.avg f ∧ pmass.avg f ≤ 1 :=
    FiniteProbabilityMass.avg_mem_Icc pmass f hf
  have hquad : (pmass.avg f - 0) * (1 - pmass.avg f) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (pmass.avg f - 1 / 2)]
  calc
    (prefixCoefficientModel ER N f).variance
        = FiniteProbabilityMass.variance pmass f := hvar_eq
    _ ≤ (pmass.avg f - 0) * (1 - pmass.avg f) := hbd
    _ ≤ 1 / 4 := hquad

/--
The two-coordinate source pair `(f, g)` has vector variance at most `1` when both scalar
functions are `[0,1]`-valued. This proves the unit-variance field of the complete-source smoothed
theorem for the MIST hypotheses.
-/
theorem pairVarianceLeOne_of_mem_Icc
    {PR : ℕ → FiniteProbabilityMass Ω}
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (hfg : PairFunctionsMemIcc f g) :
    PairVarianceLeOne ER n f g := by
  have hfvar :=
    prefixCoefficientModel_variance_le_quarter_of_mem_Icc
      ER (n + 1) f hfg.1
  have hgvar :=
    prefixCoefficientModel_variance_le_quarter_of_mem_Icc
      ER (n + 1) g hfg.2
  unfold PairVarianceLeOne sourceVectorModel vectorPrefixCoefficientModel
    VectorMultilinearCoefficientModel.variance
  rw [Fin.sum_univ_two]
  simp [pairVector]
  nlinarith

/--
Every coordinate of the complete-source coefficient model of `f` has low-degree influence at most
`bound`, at the degree cutoff `smoothedTruncationPowerDegree c K cutoffτ` of the smoothed theorem.
-/
def ScalarLowDegreeInfluenceBound
    {PR : ℕ → FiniteProbabilityMass Ω}
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (n : ℕ) (c K cutoffτ bound : ℝ)
    (f : NonemptyTensorPowerType Ω (n + 1) → ℝ) : Prop :=
  ∀ i : Fin ((n + 1) + 1),
    (prefixCoefficientModel ER (n + 1) f).lowDegreeInfluence
        (smoothedTruncationPowerDegree c K cutoffτ) i
      ≤ bound

/--
Scalar low-degree influence bound `τ / 2` for both `f` and `g` at the smoothed-theorem cutoff.
Summing the two coordinates gives the vector-pair budget `τ`.
-/
def ScalarPairLowDegreeInfluenceBound
    {PR : ℕ → FiniteProbabilityMass Ω}
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (n : ℕ) (c K τ : ℝ)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) : Prop :=
  ScalarLowDegreeInfluenceBound ER n c K τ (τ / 2) f ∧
    ScalarLowDegreeInfluenceBound ER n c K τ (τ / 2) g

/--
Every coordinate of the complete-source coefficient model of `f` has degree-`d` low-degree
influence at most `bound`.
-/
def ScalarLowDegreeInfluenceAtDegreeBound
    {PR : ℕ → FiniteProbabilityMass Ω}
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (n d : ℕ) (bound : ℝ)
    (f : NonemptyTensorPowerType Ω (n + 1) → ℝ) : Prop :=
  ∀ i : Fin ((n + 1) + 1),
    (prefixCoefficientModel ER (n + 1) f).lowDegreeInfluence d i ≤ bound

/--
The scalar influence hypothesis at one common degree cutoff `d`, for both `f` and `g`, as in the
statement of Theorem 6.3. It replaces the four separate smoothed-theorem cutoff hypotheses once
`d` dominates all four cutoffs.
-/
def ScalarPairLowDegreeInfluenceAtDegreeBound
    {PR : ℕ → FiniteProbabilityMass Ω}
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (n d : ℕ) (bound : ℝ)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) : Prop :=
  ScalarLowDegreeInfluenceAtDegreeBound ER n d bound f ∧
    ScalarLowDegreeInfluenceAtDegreeBound ER n d bound g

/-- The common MIST cutoff dominating the four degree cutoffs of the smoothed theorem. -/
def bonamiMISTCommonInfluenceCutoff
    (cχUpper cζUpper cχLower cζLower K τ : ℝ) : ℕ :=
  max (smoothedTruncationPowerDegree cχUpper K τ)
    (max (smoothedTruncationPowerDegree cζUpper K τ)
      (max (smoothedTruncationPowerDegree cχLower K τ)
        (smoothedTruncationPowerDegree cζLower K τ)))

theorem scalarLowDegreeInfluenceBound_of_degreeBound
    {PR : ℕ → FiniteProbabilityMass Ω}
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    {d : ℕ} {c K cutoffτ bound : ℝ}
    (f : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (hcut :
      smoothedTruncationPowerDegree c K cutoffτ ≤ d)
    (H : ScalarLowDegreeInfluenceAtDegreeBound ER n d bound f) :
    ScalarLowDegreeInfluenceBound ER n c K cutoffτ bound f := by
  intro i
  exact
    ((prefixCoefficientModel ER (n + 1) f).lowDegreeInfluence_mono hcut i).trans
      (H i)

theorem scalarPairLowDegreeInfluenceBound_of_degreeBound
    {PR : ℕ → FiniteProbabilityMass Ω}
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    {d : ℕ} {c K cutoffτ : ℝ}
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (hcut :
      smoothedTruncationPowerDegree c K cutoffτ ≤ d)
    (H : ScalarPairLowDegreeInfluenceAtDegreeBound ER n d (cutoffτ / 2) f g) :
    ScalarPairLowDegreeInfluenceBound ER n c K cutoffτ f g := by
  exact
    ⟨scalarLowDegreeInfluenceBound_of_degreeBound ER f hcut H.1,
      scalarLowDegreeInfluenceBound_of_degreeBound ER g hcut H.2⟩

/-- Low-degree influence of the vector pair is the sum of the two scalar influences. -/
theorem sourceVectorModel_pairVector_lowDegreeInfluence_eq
    {PR : ℕ → FiniteProbabilityMass Ω}
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (d : ℕ) (i : Fin ((n + 1) + 1)) :
    (sourceVectorModel ER (n + 1) (pairVector f g)).lowDegreeInfluence d i
      =
    (prefixCoefficientModel ER (n + 1) f).lowDegreeInfluence d i +
      (prefixCoefficientModel ER (n + 1) g).lowDegreeInfluence d i := by
  unfold sourceVectorModel vectorPrefixCoefficientModel
    VectorMultilinearCoefficientModel.lowDegreeInfluence
  rw [Fin.sum_univ_two]
  simp [pairVector]

/--
Scalar pair low-influence bounds imply the vector-pair low-influence bound required by the
complete-source smoothed theorem.
-/
theorem pairLowDegreeInfluenceBound_of_scalarPair
    {PR : ℕ → FiniteProbabilityMass Ω}
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (c K τ : ℝ)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (H : ScalarPairLowDegreeInfluenceBound ER n c K τ f g) :
    PairLowDegreeInfluenceBound ER n c K τ f g := by
  intro i
  rw [sourceVectorModel_pairVector_lowDegreeInfluence_eq]
  have hf := H.1 i
  have hg := H.2 i
  linarith

/--
Fixed-parameter hypotheses of the Bonami-smoothed MIST statement in scalar form.

Compared with `BonamiMISTPairInputs`, this structure asks for scalar low-degree influence bounds
on `f` and `g`, as in the paper; the vector-pair bounds and unit variance are derived from those
scalar facts and `[0,1]`-valuedness.
-/
structure BonamiMISTScalarInputs
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {ρ ε τ γ K cχUpper cζUpper cχLower cζLower : ℝ}
    (n : ℕ) (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) : Prop where
  smoothingProduct : BonamiProductSmoothingError PR n γ ε f g
  targetUpper : BonamiTargetUpperRange PR PS ER ES n γ f g
  smallUpperχ : ScalarPairLowDegreeInfluenceBound ER n cχUpper K τ f g
  smallUpperζ : ScalarPairLowDegreeInfluenceBound ER n cζUpper K τ f g
  smallLowerχ : ScalarPairLowDegreeInfluenceBound ER n cχLower K τ f g
  smallLowerζ : ScalarPairLowDegreeInfluenceBound ER n cζLower K τ f g
  clampedUpper : BonamiClampedUpperBound PR PS ER ES n ρ γ f g
  clampedLower : BonamiClampedLowerBound PR PS ER ES n ρ γ f g

/--
Scalar hypotheses with one common low-degree influence cutoff.

This is closer to the displayed hypothesis of Theorem 6.3 of Mossel's paper: the caller supplies
one scalar low-degree influence bound at a cutoff dominating the four cutoffs chosen by the
smoothed theorem. The four cutoff-specific influence hypotheses are derived by monotonicity.
-/
structure BonamiMISTCommonInfluenceInputs
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {ρ ε τ γ K cχUpper cζUpper cχLower cζLower : ℝ}
    (n : ℕ) (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) : Prop where
  smoothingProduct : BonamiProductSmoothingError PR n γ ε f g
  targetUpper : BonamiTargetUpperRange PR PS ER ES n γ f g
  commonSmall :
    ScalarPairLowDegreeInfluenceAtDegreeBound ER n
      (bonamiMISTCommonInfluenceCutoff
        cχUpper cζUpper cχLower cζLower K τ)
      (τ / 2) f g
  clampedUpper : BonamiClampedUpperBound PR PS ER ES n ρ γ f g
  clampedLower : BonamiClampedLowerBound PR PS ER ES n ρ γ f g

theorem bonamiMISTScalarInputs_of_commonInfluenceInputs
    {PR PS : ℕ → FiniteProbabilityMass Ω}
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {ρ ε τ γ K cχUpper cζUpper cχLower cζLower : ℝ}
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (H : BonamiMISTCommonInfluenceInputs PR PS ER ES
      (ρ := ρ) (ε := ε) (τ := τ) (γ := γ) (K := K)
      (cχUpper := cχUpper) (cζUpper := cζUpper)
      (cχLower := cχLower) (cζLower := cζLower)
      n f g) :
    BonamiMISTScalarInputs PR PS ER ES
      (ρ := ρ) (ε := ε) (τ := τ) (γ := γ) (K := K)
      (cχUpper := cχUpper) (cζUpper := cζUpper)
      (cχLower := cχLower) (cζLower := cζLower)
      n f g := by
  let d :=
    bonamiMISTCommonInfluenceCutoff
      cχUpper cζUpper cχLower cζLower K τ
  have hχUpper :
      smoothedTruncationPowerDegree cχUpper K τ ≤ d := by
    dsimp [d, bonamiMISTCommonInfluenceCutoff]
    exact le_max_left _ _
  have hζUpper :
      smoothedTruncationPowerDegree cζUpper K τ ≤ d := by
    dsimp [d, bonamiMISTCommonInfluenceCutoff]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hχLower :
      smoothedTruncationPowerDegree cχLower K τ ≤ d := by
    dsimp [d, bonamiMISTCommonInfluenceCutoff]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  have hζLower :
      smoothedTruncationPowerDegree cζLower K τ ≤ d := by
    dsimp [d, bonamiMISTCommonInfluenceCutoff]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  exact
    ⟨H.smoothingProduct, H.targetUpper,
      scalarPairLowDegreeInfluenceBound_of_degreeBound ER f g hχUpper H.commonSmall,
      scalarPairLowDegreeInfluenceBound_of_degreeBound ER f g hζUpper H.commonSmall,
      scalarPairLowDegreeInfluenceBound_of_degreeBound ER f g hχLower H.commonSmall,
      scalarPairLowDegreeInfluenceBound_of_degreeBound ER f g hζLower H.commonSmall,
      H.clampedUpper, H.clampedLower⟩

/-- Scalar MIST hypotheses imply the vector-pair hypotheses `BonamiMISTPairInputs`. -/
theorem bonamiMISTPairInputs_of_scalarInputs
    {PR PS : ℕ → FiniteProbabilityMass Ω}
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {ρ ε τ γ K cχUpper cζUpper cχLower cζLower : ℝ}
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (hfg : PairFunctionsMemIcc f g)
    (H : BonamiMISTScalarInputs PR PS ER ES
      (ρ := ρ) (ε := ε) (τ := τ) (γ := γ) (K := K)
      (cχUpper := cχUpper) (cζUpper := cζUpper)
      (cχLower := cχLower) (cζLower := cζLower)
      n f g) :
    BonamiMISTPairInputs PR PS ER ES
      (ρ := ρ) (ε := ε) (τ := τ) (γ := γ) (K := K)
      (cχUpper := cχUpper) (cζUpper := cζUpper)
      (cχLower := cχLower) (cζLower := cζLower)
      n f g where
  smoothingProduct := H.smoothingProduct
  targetUpper := H.targetUpper
  smallUpperχ := pairLowDegreeInfluenceBound_of_scalarPair ER cχUpper K τ f g
    H.smallUpperχ
  smallUpperζ := pairLowDegreeInfluenceBound_of_scalarPair ER cζUpper K τ f g
    H.smallUpperζ
  smallLowerχ := pairLowDegreeInfluenceBound_of_scalarPair ER cχLower K τ f g
    H.smallLowerχ
  smallLowerζ := pairLowDegreeInfluenceBound_of_scalarPair ER cζLower K τ f g
    H.smallLowerζ
  pairVariance := pairVarianceLeOne_of_mem_Icc ER f g hfg
  clampedUpper := H.clampedUpper
  clampedLower := H.clampedLower

/--
Bonami-smoothed complete-source version of Theorem 6.3 of Mossel's paper with scalar influence
hypotheses.

The low-influence assumptions are scalar bounds on `f` and `g`; all vector-pair coefficient
fields required by the finite smoothed theorem are constructed in the proof.
-/
theorem exists_tauThreshold_twoFunctionTwoSided_of_bonamiSmoothing_scalarInputs
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {α γ : ℝ}
    (hatomR : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PR i) α)
    (hatomS : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PS i) α)
    (hmatch : ∀ i : Fin ((n + 1) + 1),
      DegreeTwoMomentMatch (PR i) (PS i)
        ((sequenceEnsemble ER i).basis)
        (ES i).basis)
    (hα0 : 0 < α)
    (hγ0 : 0 < γ)
    (hγ1 : γ < 1)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (hfg : PairFunctionsMemIcc f g) :
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K →
      ∃ cχUpper CχUpper cζUpper CζUpper : ℝ,
      ∃ cχLower CχLower cζLower CζLower : ℝ,
        0 < cχUpper ∧ 0 < CχUpper ∧
        0 < cζUpper ∧ 0 < CζUpper ∧
        0 < cχLower ∧ 0 < CχLower ∧
        0 < cζLower ∧ 0 < CζLower ∧
        ∀ ρ ε : ℝ,
          0 < ρ ∧ ρ < 1 →
          0 < ε →
          0 < K →
          ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 / 2 ∧
            ∀ τ : ℝ,
              0 < τ →
              τ ≤ τ₀ →
              BonamiMISTScalarInputs PR PS ER ES
                (ρ := ρ) (ε := ε) (τ := τ) (γ := γ) (K := K)
                (cχUpper := cχUpper) (cζUpper := cζUpper)
                (cχLower := cχLower) (cζLower := cζLower)
                n f g →
              CompleteSourceMISTTwoFunctionConclusion PR ρ ε f g := by
  rcases exists_tauThreshold_twoFunctionTwoSided_of_bonamiSmoothing_pairInputs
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
  intro ρ ε hρ hε hKpos
  rcases hcore ρ ε hρ hε hKpos with
    ⟨τ₀, hτ₀, hτ₀half, hτcore⟩
  refine ⟨τ₀, hτ₀, hτ₀half, ?_⟩
  intro τ hτ hτle H
  exact hτcore τ hτ hτle
    (bonamiMISTPairInputs_of_scalarInputs ER ES f g hfg H)

/--
Bonami-smoothed complete-source version of Theorem 6.3 of Mossel's paper with one common
influence cutoff.

Compared with `exists_tauThreshold_twoFunctionTwoSided_of_bonamiSmoothing_scalarInputs`, the
low-influence hypothesis is a single scalar pair bound at the maximum of the four cutoffs. The
cutoff-specific bounds are derived in the proof by monotonicity of low-degree influence.
-/
theorem exists_tauThreshold_twoFunctionTwoSided_of_bonamiSmoothing_commonInfluenceInputs
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {α γ : ℝ}
    (hatomR : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PR i) α)
    (hatomS : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PS i) α)
    (hmatch : ∀ i : Fin ((n + 1) + 1),
      DegreeTwoMomentMatch (PR i) (PS i)
        ((sequenceEnsemble ER i).basis)
        (ES i).basis)
    (hα0 : 0 < α)
    (hγ0 : 0 < γ)
    (hγ1 : γ < 1)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (hfg : PairFunctionsMemIcc f g) :
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K →
      ∃ cχUpper CχUpper cζUpper CζUpper : ℝ,
      ∃ cχLower CχLower cζLower CζLower : ℝ,
        0 < cχUpper ∧ 0 < CχUpper ∧
        0 < cζUpper ∧ 0 < CζUpper ∧
        0 < cχLower ∧ 0 < CχLower ∧
        0 < cζLower ∧ 0 < CζLower ∧
        ∀ ρ ε : ℝ,
          0 < ρ ∧ ρ < 1 →
          0 < ε →
          0 < K →
          ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 / 2 ∧
            ∀ τ : ℝ,
              0 < τ →
              τ ≤ τ₀ →
              BonamiMISTCommonInfluenceInputs PR PS ER ES
                (ρ := ρ) (ε := ε) (τ := τ) (γ := γ) (K := K)
                (cχUpper := cχUpper) (cζUpper := cζUpper)
                (cχLower := cχLower) (cζLower := cζLower)
                n f g →
              CompleteSourceMISTTwoFunctionConclusion PR ρ ε f g := by
  rcases exists_tauThreshold_twoFunctionTwoSided_of_bonamiSmoothing_scalarInputs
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
  intro ρ ε hρ hε hKpos
  rcases hcore ρ ε hρ hε hKpos with
    ⟨τ₀, hτ₀, hτ₀half, hτcore⟩
  refine ⟨τ₀, hτ₀, hτ₀half, ?_⟩
  intro τ hτ hτle H
  exact hτcore τ hτ hτle
    (bonamiMISTScalarInputs_of_commonInfluenceInputs ER ES f g H)

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
