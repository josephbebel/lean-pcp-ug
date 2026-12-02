import Invariance.Mossel.Multilinear.Permutation
import Invariance.Mossel.CJ.AlphaFactorAbsorption
import Invariance.Mossel.MIST.Replacement.HeadBudget

/-!
# Gaussian head `ζ` replacement bound at the paper's scale

`Invariance.Mossel.MIST.Replacement.HeadBudget` proves the finite-to-Gaussian head replacement
estimate with its cubic budget bounded by `Inf_i^{≤ d}(Q) * sqrt (Inf_i^{≤ d}(Q))`. This file
puts that estimate in the form used in the proof of Theorem 6.3 (Majority is Stablest, MIST) of
Mossel, *Gaussian bounds for noise correlation of functions*: the finite-atom hypercontractive
constant is rewritten as `propBddCjAlphaFactor`, and low influence plus unit low-degree variance
turn the cubic influence term into `sqrt τ`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace MultilinearCoefficientModel

variable {n m : ℕ} (Q : MultilinearCoefficientModel n m)

/--
Low-degree influence at a single coordinate is bounded by the whole
low-degree variance.  This is the coefficient subset inclusion used when
turning one-coordinate cubic budgets into the paper's `sqrt τ` scale.
-/
theorem lowDegreeInfluence_le_lowDegreeVariance (d : ℕ) (i : Fin n) :
    Q.lowDegreeInfluence d i ≤ Q.lowDegreeVariance d := by
  unfold lowDegreeInfluence lowDegreeVariance
  exact Finset.sum_le_sum fun σ _hσ => by
    by_cases hterm : Q.degree σ ≤ d ∧ σ i ≠ 0
    · have hnonzero : σ ≠ zeroMultiIndex n m := by
        intro hσ
        exact hterm.2 (by simp [hσ, zeroMultiIndex])
      simp [hterm, hnonzero]
    · have hright_nonneg :
        0 ≤
          (if σ = zeroMultiIndex n m then 0 else
            if Q.degree σ ≤ d then Q.coeffSq σ else 0) := by
        by_cases hzero : σ = zeroMultiIndex n m
        · simp [hzero]
        · by_cases hdeg : Q.degree σ ≤ d
          · simp [hzero, hdeg, Q.coeffSq_nonneg σ]
          · simp [hzero, hdeg]
      simpa [hterm] using hright_nonneg

end MultilinearCoefficientModel

namespace VectorMultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω]
variable {m n k : ℕ}

theorem lowDegreeInfluence_le_lowDegreeVariance
    (Q : VectorMultilinearCoefficientModel n m k)
    (d : ℕ) (i : Fin n) :
    Q.lowDegreeInfluence d i ≤ Q.lowDegreeVariance d := by
  unfold lowDegreeInfluence lowDegreeVariance
  exact Finset.sum_le_sum fun j _hj =>
    (Q.coord j).lowDegreeInfluence_le_lowDegreeVariance d i

theorem lowDegreeVariance_permuteCoords
    (Q : VectorMultilinearCoefficientModel n m k)
    (π : Equiv.Perm (Fin n)) (d : ℕ) :
    (Q.permuteCoords π).lowDegreeVariance d = Q.lowDegreeVariance d := by
  calc
    (Q.permuteCoords π).lowDegreeVariance d
        = ((Q.permuteCoords π).lowDegreePart d).variance := by
        rw [(Q.permuteCoords π).variance_lowDegreePart_eq d]
    _ = ((Q.lowDegreePart d).permuteCoords π).variance := by
        rw [Q.lowDegreePart_permuteCoords π d]
    _ = (Q.lowDegreePart d).variance := by
        rw [(Q.lowDegreePart d).variance_permuteCoords π]
    _ = Q.lowDegreeVariance d := by
        rw [Q.variance_lowDegreePart_eq d]

/--
The pointwise cubic influence budget becomes `sqrt τ` under the usual
low-influence and unit low-degree-variance hypotheses.
-/
theorem lowDegreeInfluence_mul_sqrt_le_sqrt_of_small_variance
    (Q : VectorMultilinearCoefficientModel n m k)
    {τ : ℝ} {d : ℕ} (i : Fin n)
    (hsmall : Q.lowDegreeInfluence d i ≤ τ)
    (hvar : Q.lowDegreeVariance d ≤ 1) :
    Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i)
      ≤ Real.sqrt τ := by
  have hIle1 :
      Q.lowDegreeInfluence d i ≤ 1 :=
    (Q.lowDegreeInfluence_le_lowDegreeVariance d i).trans hvar
  calc
    Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i)
        ≤ 1 * Real.sqrt (Q.lowDegreeInfluence d i) :=
        mul_le_mul_of_nonneg_right hIle1
          (Real.sqrt_nonneg (Q.lowDegreeInfluence d i))
    _ = Real.sqrt (Q.lowDegreeInfluence d i) := by
        ring
    _ ≤ Real.sqrt τ :=
        Real.sqrt_le_sqrt hsmall

/--
Finite source side of the head finite-to-Gaussian `ζ` replacement: the tensor-prefix average of
the smoothed `ζ_λ` applied to the low-degree part of `Q`.
-/
def headFiniteZetaSource
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (P0 : FiniteProbabilityMass Ω)
    (Ptail : ℕ → FiniteProbabilityMass Ω)
    (E0 : FiniteOrthonormalEnsemble P0 m)
    (Etail : ∀ t : ℕ, FiniteOrthonormalEnsemble (Ptail t) m)
    (lam : ℝ) (d : ℕ) : ℝ :=
  let prob := headConsProb P0 Ptail
  let E := headConsEnsemble E0 Etail
  (FiniteProbabilityMass.tensorPrefixMass prob (n + 1)).avg
    (fun x : NonemptyTensorPowerType Ω (n + 1) =>
      truncSmoothApprox lam ((Q.lowDegreePart d).tensorPrefixEval prob E x))

/--
Gaussian target side of the head finite-to-Gaussian `ζ` replacement: the same average with the
head coordinate replaced by the Gaussian coefficient block (the tail stays finite).
-/
def headGaussianZetaTarget
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (P0 : FiniteProbabilityMass Ω)
    (Ptail : ℕ → FiniteProbabilityMass Ω)
    (E0 : FiniteOrthonormalEnsemble P0 m)
    (Etail : ∀ t : ℕ, FiniteOrthonormalEnsemble (Ptail t) m)
    (lam : ℝ) (d : ℕ) : ℝ :=
  let prob := headConsProb P0 Ptail
  let E := headConsEnsemble E0 Etail
  let PB := FiniteProbabilityMass.tensorPrefixMass Ptail n
  PB.avg
    (fun xtail : NonemptyTensorPowerType Ω n =>
      gaussianMean (gaussianCoeffTargetDim ((n + 1) + 1) m)
        (fun x : Fin (gaussianCoeffTargetDim ((n + 1) + 1) m) → ℝ =>
          truncSmoothApprox lam
            (fun j : Fin k =>
              Q.tensorPrefixHeadLowDegreeInactiveValue d prob E j xtail +
                basisLinearEval
                  (fun a x => gaussianCoordBasisValue x
                    (0 : Fin ((n + 1) + 1)) a)
                  (Q.tensorPrefixHeadLowDegreeActiveCoeff d prob E j xtail) x)))

/--
Absolute head finite-to-Gaussian `ζ` replacement gap.
-/
def headFiniteGaussianZetaGap
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (P0 : FiniteProbabilityMass Ω)
    (Ptail : ℕ → FiniteProbabilityMass Ω)
    (E0 : FiniteOrthonormalEnsemble P0 m)
    (Etail : ∀ t : ℕ, FiniteOrthonormalEnsemble (Ptail t) m)
    (lam : ℝ) (d : ℕ) : ℝ :=
  |Q.headFiniteZetaSource P0 Ptail E0 Etail lam d -
    Q.headGaussianZetaTarget P0 Ptail E0 Etail lam d|

lemma one_div_propBddEta3_pow_pow_three_eq_alphaFactor
    {α : ℝ} (hα0 : 0 < α) (d : ℕ) :
    (1 / (Invariance.MOO.propBddEta3 α) ^ d) ^ (3 : ℕ) =
      propBddCjAlphaFactor α d := by
  rw [one_div]
  rw [inv_pow]
  rw [show
      ((Invariance.MOO.propBddEta3 α) ^ d) ^ (3 : ℕ) =
        (Invariance.MOO.propBddEta3 α) ^ (3 * d) by
      calc
        ((Invariance.MOO.propBddEta3 α) ^ d) ^ (3 : ℕ)
            = (Invariance.MOO.propBddEta3 α) ^ (d * 3) := by
            rw [pow_mul]
        _ = (Invariance.MOO.propBddEta3 α) ^ (3 * d) := by
            rw [Nat.mul_comm d 3]]
  rw [← one_div]
  exact inv_propBddEta3_pow_eq_alphaFactor hα0 d

lemma inv_propBddEta3_pow_d_pow_three_eq_alphaFactor
    {α : ℝ} (hα0 : 0 < α) (d : ℕ) :
    (((Invariance.MOO.propBddEta3 α) ^ d) ^ (3 : ℕ))⁻¹ =
      propBddCjAlphaFactor α d := by
  rw [show
      ((Invariance.MOO.propBddEta3 α) ^ d) ^ (3 : ℕ) =
        (Invariance.MOO.propBddEta3 α) ^ (3 * d) by
      calc
        ((Invariance.MOO.propBddEta3 α) ^ d) ^ (3 : ℕ)
            = (Invariance.MOO.propBddEta3 α) ^ (d * 3) := by
            rw [pow_mul]
        _ = (Invariance.MOO.propBddEta3 α) ^ (3 * d) := by
            rw [Nat.mul_comm d 3]]
  rw [← one_div]
  exact inv_propBddEta3_pow_eq_alphaFactor hα0 d

/--
Head finite-to-Gaussian `ζ` bound with the finite-atom constant written in
the `propBddCjAlphaFactor` form used by the finite-source replacement theorem (Theorem 4.1 of
Mossel's paper).
-/
theorem headFiniteGaussianZetaGap_le_lowDegreeInfluence_alphaFactor
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (P0 : FiniteProbabilityMass Ω)
    (Ptail : ℕ → FiniteProbabilityMass Ω)
    (E0 : FiniteOrthonormalEnsemble P0 m)
    (Etail : ∀ t : ℕ, FiniteOrthonormalEnsemble (Ptail t) m)
    {α lam : ℝ} (hα0 : 0 < α)
    (hatom : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast
        (headConsProb P0 Ptail t) α)
    (hlam : 0 < lam)
    (d : ℕ) :
    Q.headFiniteGaussianZetaGap P0 Ptail E0 Etail lam d
      ≤
    (40 / lam) / 6 *
      (3 *
        ((k : ℝ) *
          (propBddCjAlphaFactor α d *
            (Q.lowDegreeInfluence d 0 *
              Real.sqrt (Q.lowDegreeInfluence d 0))))) := by
  have hbase :=
    Q.abs_avg_truncSmoothApprox_tensorPrefixLowDegree_head_finite_gaussian_le_lowDegreeInfluence
      P0 Ptail E0 Etail hα0 hatom hlam d
  simpa [headFiniteGaussianZetaGap, headFiniteZetaSource,
    headGaussianZetaTarget,
    one_div_propBddEta3_pow_pow_three_eq_alphaFactor hα0 d,
    inv_propBddEta3_pow_d_pow_three_eq_alphaFactor hα0 d,
    mul_assoc] using hbase

/--
Head finite-to-Gaussian `ζ` bound at the paper's scale: under low influence and unit
low-degree variance, the one-coordinate error is `O(A^d λ^{-1} sqrt τ)`.
-/
theorem headFiniteGaussianZetaGap_le_sqrtTau_alphaFactor
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (P0 : FiniteProbabilityMass Ω)
    (Ptail : ℕ → FiniteProbabilityMass Ω)
    (E0 : FiniteOrthonormalEnsemble P0 m)
    (Etail : ∀ t : ℕ, FiniteOrthonormalEnsemble (Ptail t) m)
    {α τ lam : ℝ} (hα0 : 0 < α)
    (hatom : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast
        (headConsProb P0 Ptail t) α)
    (hlam : 0 < lam)
    (d : ℕ)
    (hsmall : Q.lowDegreeInfluence d 0 ≤ τ)
    (hvar : Q.lowDegreeVariance d ≤ 1) :
    Q.headFiniteGaussianZetaGap P0 Ptail E0 Etail lam d
      ≤
    (3 * (40 / 6) * (k : ℝ) * propBddCjAlphaFactor α d) *
      ((1 / lam) * Real.sqrt τ) := by
  let I : ℝ := Q.lowDegreeInfluence d (0 : Fin ((n + 1) + 1)) *
    Real.sqrt (Q.lowDegreeInfluence d (0 : Fin ((n + 1) + 1)))
  let C : ℝ := 3 * (40 / 6) * (k : ℝ) * propBddCjAlphaFactor α d
  have hbase :=
    Q.headFiniteGaussianZetaGap_le_lowDegreeInfluence_alphaFactor
      P0 Ptail E0 Etail hα0 hatom hlam d
  have hI : I ≤ Real.sqrt τ := by
    dsimp [I]
    exact Q.lowDegreeInfluence_mul_sqrt_le_sqrt_of_small_variance
      (0 : Fin ((n + 1) + 1)) hsmall hvar
  have hC : 0 ≤ C := by
    have hαfactor : 0 ≤ propBddCjAlphaFactor α d := by
      rw [propBddCjAlphaFactor_eq_base_pow]
      exact pow_nonneg propBddCjAlphaBase_nonneg d
    have hpref : 0 ≤ 3 * (40 / 6 : ℝ) := by norm_num
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    simpa [C, mul_assoc] using mul_nonneg (mul_nonneg hpref hk) hαfactor
  have hlinv : 0 ≤ 1 / lam := by
    positivity
  calc
    Q.headFiniteGaussianZetaGap P0 Ptail E0 Etail lam d
        ≤ (40 / lam) / 6 *
          (3 *
            ((k : ℝ) *
              (propBddCjAlphaFactor α d * I))) := by
            simpa [I, mul_assoc] using hbase
    _ = C * ((1 / lam) * I) := by
        dsimp [C]
        ring
    _ ≤ C * ((1 / lam) * Real.sqrt τ) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hI hlinv) hC

/--
Arbitrary-coordinate version of `headFiniteGaussianZetaGap_le_sqrtTau_alphaFactor`, obtained by
moving the replacement coordinate to the head through a coordinate permutation.
-/
theorem permutedHeadFiniteGaussianZetaGap_le_sqrtTau_alphaFactor
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (π : Equiv.Perm (Fin ((n + 1) + 1)))
    (P0 : FiniteProbabilityMass Ω)
    (Ptail : ℕ → FiniteProbabilityMass Ω)
    (E0 : FiniteOrthonormalEnsemble P0 m)
    (Etail : ∀ t : ℕ, FiniteOrthonormalEnsemble (Ptail t) m)
    {α τ lam : ℝ} (hα0 : 0 < α)
    (hatom : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast
        (headConsProb P0 Ptail t) α)
    (hlam : 0 < lam)
    (d : ℕ)
    (hsmall : Q.lowDegreeInfluence d (π 0) ≤ τ)
    (hvar : Q.lowDegreeVariance d ≤ 1) :
    (Q.permuteCoords π).headFiniteGaussianZetaGap P0 Ptail E0 Etail lam d
      ≤
    (3 * (40 / 6) * (k : ℝ) * propBddCjAlphaFactor α d) *
      ((1 / lam) * Real.sqrt τ) := by
  have hsmall_perm :
      (Q.permuteCoords π).lowDegreeInfluence d 0 ≤ τ := by
    rw [Q.lowDegreeInfluence_permuteCoords π d 0]
    exact hsmall
  have hvar_perm :
      (Q.permuteCoords π).lowDegreeVariance d ≤ 1 := by
    rw [Q.lowDegreeVariance_permuteCoords π d]
    exact hvar
  exact
    (Q.permuteCoords π).headFiniteGaussianZetaGap_le_sqrtTau_alphaFactor
      P0 Ptail E0 Etail hα0 hatom hlam d hsmall_perm hvar_perm

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
