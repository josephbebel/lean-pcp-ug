import Boolean.Noise.Agreement
import Gaussian.Borell.StabilityBound
import Invariance.Mossel.BooleanCube.Cut

/-!
# Influence witnesses for the Boolean agreement test

An agreement score above the Gaussian benchmark forces a large
low-degree Walsh influence. The witness uses the threshold supplied by
Mossel's two-function theorem, with the error made strictly smaller than
the agreement gap.
-/

namespace Invariance.Mossel.BooleanNoise

open Boolean Boolean.Cube Gaussian
open CompleteFiniteOrthonormalEnsemble

noncomputable section

/-- An agreement gap of `ε > 0` gives a low-degree influence above a
threshold chosen before the dimension. -/
theorem exists_walshLowDegreeInfluence_of_agreementScore_ge
    (ρ ε : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
      ∀ (n : ℕ) (f : BooleanCube n → ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
        agreementGaussianBaseline ρ (booleanMean f) + ε ≤ agreementScore ρ f →
        ∃ i : Fin n, τ < walshLowDegreeInfluence f
          (mistPaperLowDegreeCutoff ((1 - ρ) / 4) τ) i := by
  have ha : |ρ| = ρ := abs_of_pos hρ.1
  obtain ⟨τ, hτ0, hτ1, hbound⟩ :=
    exists_noisePairExpectation_product_bounds ρ (ε / 4) (ha.symm ▸ hρ.2) (by positivity)
  refine ⟨τ, hτ0, hτ1, fun n f hrange hscore => ?_⟩
  have hgap : borelGamma ρ (booleanMean f) + ε / 2 ≤ booleanNoiseStability ρ f := by
    unfold agreementGaussianBaseline agreementScore at hscore
    linarith
  cases n with
  | zero =>
      let x₀ : BooleanCube 0 := Fin.elim0
      have hf : f = fun _ => f x₀ :=
        funext fun x => congrArg f (Subsingleton.elim x x₀)
      have hmean : booleanMean f = f x₀ := by
        rw [hf]
        simp [booleanMean, Probability.avg]
      have hstab : booleanNoiseStability ρ f = f x₀ * f x₀ := by
        change noiseStability ρ f = _
        rw [← noisePairExpectation_mul_self, hf, noisePairExpectation_const]
      have hval := hrange x₀
      have hJ := mul_le_borellJ_of_Icc (f x₀) (f x₀) ρ hval hval hρ
      rw [hmean, hstab, borelGamma] at hgap
      exfalso
      linarith
  | succ n =>
      by_contra! hsmall
      have hInf : ∀ i, max
          (walshLowDegreeInfluence f (mistPaperLowDegreeCutoff ((1 - |ρ|) / 4) τ) i)
          (walshLowDegreeInfluence f (mistPaperLowDegreeCutoff ((1 - |ρ|) / 4) τ) i) ≤ τ := by
        intro i
        rw [ha, max_self]
        exact hsmall i
      have hupper := (hbound n f f hrange hrange hInf).2
      rw [noisePairExpectation_mul_self, ha, ← booleanMean_eq_cubeAvg] at hupper
      change booleanNoiseStability ρ f ≤ borelGamma ρ (booleanMean f) + ε / 4 at hupper
      linarith

/-- The witness also applies to the actual probability that two correlated
samples have the same Boolean output. -/
theorem exists_walshLowDegreeInfluence_of_noiseAgreementProbability_ge
    (ρ ε : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
      ∀ (n : ℕ) (f : BooleanCube n → Bool),
        let F : BooleanCube n → ℝ := fun x => (f x).toNat
        agreementGaussianBaseline ρ (booleanMean F) + ε ≤ noiseAgreementProbability ρ f f →
          ∃ i : Fin n, τ < walshLowDegreeInfluence F
            (mistPaperLowDegreeCutoff ((1 - ρ) / 4) τ) i := by
  obtain ⟨τ, hτ0, hτ1, h⟩ := exists_walshLowDegreeInfluence_of_agreementScore_ge ρ ε hρ hε
  refine ⟨τ, hτ0, hτ1, fun n f => ?_⟩
  dsimp only
  rw [← agreementScore_eq_noiseAgreementProbability]
  exact h n _ fun x => by cases hx : f x <;> norm_num [hx, Bool.toNat]

end

end Invariance.Mossel.BooleanNoise
