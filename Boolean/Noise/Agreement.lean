import Boolean.Noise.Cut
import Boolean.Noise.Stability
import Gaussian.Borell.J.Basic

/-!
# The Boolean noise agreement test

The Fourier calculation gives the agreement score of a dictator and the
exact stability of linear combinations of two distinct Walsh characters.
-/

namespace Boolean

open Finset
open scoped BigOperators

namespace Cube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem fhat_two_characters (a b : ℝ) (A B S : Finset ι) :
    fhat (fun x => a * χ A x + b * χ B x) S =
      (if S = A then a else 0) + (if S = B then b else 0) := by
  have hlin : fhat (fun x => a * χ A x + b * χ B x) S =
      a * fhat (χ A) S + b * fhat (χ B) S := by
    unfold fhat ip avg
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hlin, fhat, fhat, chi_orthonormal, chi_orthonormal]
  simp [mul_ite, eq_comm]

/-- Stability is diagonal on a sum of two distinct Walsh characters. -/
theorem noiseStability_two_characters (ρ a b : ℝ) {A B : Finset ι} (hAB : A ≠ B) :
    noiseStability ρ (fun x => a * χ A x + b * χ B x) =
      ρ ^ A.card * a ^ 2 + ρ ^ B.card * b ^ 2 := by
  have hterm (S : Finset ι) :
      ρ ^ S.card * ((if S = A then a else 0) + (if S = B then b else 0)) ^ 2 =
        (if S = A then ρ ^ A.card * a ^ 2 else 0) +
          (if S = B then ρ ^ B.card * b ^ 2 else 0) := by
    by_cases hSA : S = A <;> by_cases hSB : S = B <;> simp_all
  unfold noiseStability
  simp_rw [fhat_two_characters, hterm]
  simp [Finset.sum_add_distrib]

end Cube

open Cube

variable {n : ℕ}

theorem booleanMean_eq_cubeAvg (f : BooleanCube n → ℝ) :
    booleanMean f = Cube.avg f := by
  simp [booleanMean, Probability.avg, Cube.avg, div_eq_mul_inv, mul_comm]

/-- The affine form of noise agreement for a `{0,1}`-valued function. -/
noncomputable def agreementScore (ρ : ℝ) (f : BooleanCube n → ℝ) : ℝ :=
  1 - 2 * booleanMean f + 2 * booleanNoiseStability ρ f

/-- The spectral agreement score equals the correlated-pair agreement probability. -/
theorem agreementScore_eq_noiseAgreementProbability (ρ : ℝ) (f : BooleanCube n → Bool) :
    agreementScore ρ (fun x => ((f x).toNat : ℝ)) = noiseAgreementProbability ρ f f := by
  let F : BooleanCube n → ℝ := fun x => (f x).toNat
  have hpoint : (fun x y => if f x = f y then (1 : ℝ) else 0) =
      fun x y => (2 : ℝ) * (F x * F y) + ((-1 : ℝ) * F x + ((-1 : ℝ) * F y + 1)) := by
    funext x y
    cases hx : f x <;> cases hy : f y <;> norm_num [F, hx, hy, Bool.toNat]
  change agreementScore ρ F = noiseAgreementProbability ρ f f
  rw [noiseAgreementProbability, hpoint, noisePairExpectation_linear,
    noisePairExpectation_linear, noisePairExpectation_linear, noisePairExpectation_left,
    noisePairExpectation_right, noisePairExpectation_const, noisePairExpectation_mul_self,
    agreementScore, booleanMean_eq_cubeAvg, booleanNoiseStability]
  ring

/-- The corresponding Gaussian comparison at mean `μ`. -/
noncomputable def agreementGaussianBaseline (ρ μ : ℝ) : ℝ :=
  1 - 2 * μ + 2 * Gaussian.borelGamma ρ μ

/-- A stability gap translates to an agreement gap of twice the size. -/
theorem agreement_gap_iff (ρ δ : ℝ) (f : BooleanCube n → ℝ) :
    agreementGaussianBaseline ρ (booleanMean f) + 2 * δ ≤ agreementScore ρ f ↔
      Gaussian.borelGamma ρ (booleanMean f) + δ ≤ booleanNoiseStability ρ f := by
  unfold agreementScore agreementGaussianBaseline
  constructor <;> intro h <;> linarith

/-- The `{0,1}` dictator on coordinate `i`. -/
def dictator01 (i : Fin n) : BooleanCube n → ℝ := fun x => if x i then 1 else 0

theorem dictator01_eq_characters (i : Fin n) :
    dictator01 i = fun x => (1 / 2 : ℝ) * χ (∅ : Finset (Fin n)) x +
      (-1 / 2 : ℝ) * χ {i} x := by
  funext x
  cases h : x i <;> norm_num [dictator01, χ, h]

theorem booleanMean_dictator01 (i : Fin n) : booleanMean (dictator01 i) = 1 / 2 := by
  rw [booleanMean_eq_cubeAvg, ← fhat_empty, dictator01_eq_characters, fhat_two_characters]
  simp

theorem booleanNoiseStability_dictator01 (ρ : ℝ) (i : Fin n) :
    booleanNoiseStability ρ (dictator01 i) = (1 + ρ) / 4 := by
  rw [booleanNoiseStability, dictator01_eq_characters, noiseStability_two_characters ρ _ _ (by simp)]
  simp
  ring

theorem agreementScore_dictator01 (ρ : ℝ) (i : Fin n) :
    agreementScore ρ (dictator01 i) = (1 + ρ) / 2 := by
  rw [agreementScore, booleanMean_dictator01, booleanNoiseStability_dictator01]
  ring

end Boolean
