import Boolean.Noise.PairExpectation

/-!
# Cuts and agreement under Boolean noise

The sign encoding expresses the cut probability by a bilinear Fourier
expansion. A coordinate dictator cuts with probability `(1 - ρ) / 2`.
-/

namespace Boolean.Cube

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The probability that two Boolean functions differ at a correlated pair. -/
def noiseCutProbability (ρ : ℝ) (f g : Ω ι → Bool) : ℝ :=
  noisePairExpectation ρ (fun x y => if f x ≠ g y then 1 else 0)

/-- The probability that two Boolean functions agree at a correlated pair. -/
def noiseAgreementProbability (ρ : ℝ) (f g : Ω ι → Bool) : ℝ :=
  noisePairExpectation ρ (fun x y => if f x = g y then 1 else 0)

theorem noiseAgreementProbability_eq_one_sub_cut (ρ : ℝ) (f g : Ω ι → Bool) :
    noiseAgreementProbability ρ f g = 1 - noiseCutProbability ρ f g := by
  have h : (fun x y => if f x = g y then (1 : ℝ) else 0) =
      fun x y => (-1 : ℝ) * (if f x ≠ g y then 1 else 0) + 1 := by
    funext x y
    by_cases he : f x = g y <;> simp [he]
  rw [noiseAgreementProbability, h, noisePairExpectation_linear, noisePairExpectation_const]
  simp [noiseCutProbability, sub_eq_add_neg, add_comm]

theorem noiseCutProbability_eq_sign (ρ : ℝ) (f g : Ω ι → Bool) :
    noiseCutProbability ρ f g =
      (1 - noisePairExpectation ρ (fun x y => sgn (f x) * sgn (g y))) / 2 := by
  have h : (fun x y => if f x ≠ g y then (1 : ℝ) else 0) =
      fun x y => -(1 / 2 : ℝ) * (sgn (f x) * sgn (g y)) + 1 / 2 := by
    funext x y
    cases hf : f x <;> cases hg : g y <;> norm_num [hf, hg]
  rw [noiseCutProbability, h, noisePairExpectation_linear, noisePairExpectation_const]
  ring

/-- The Fourier expansion of the cut between two functions on a correlated pair. -/
theorem noiseCutProbability_eq_sum (ρ : ℝ) (f g : Ω ι → Bool) :
    noiseCutProbability ρ f g =
      (1 - ∑ S : Finset ι, ρ ^ S.card * fhat (sgn ∘ f) S * fhat (sgn ∘ g) S) / 2 := by
  rw [noiseCutProbability_eq_sign]
  exact congrArg (fun v : ℝ => (1 - v) / 2)
    (noisePairExpectation_mul_eq_sum ρ (sgn ∘ f) (sgn ∘ g))

/-- Walsh characters have correlated expectation zero off the diagonal. -/
theorem noisePairExpectation_chi_mul (ρ : ℝ) (S T : Finset ι) :
    noisePairExpectation ρ (fun x y => χ S x * χ T y) =
      ρ ^ T.card * if S = T then 1 else 0 := by
  unfold noisePairExpectation
  simp_rw [Tρ_const_mul, Tρ_on_χ]
  have h : (fun x => χ S x * (ρ ^ T.card * χ T x)) =
      fun x => ρ ^ T.card * (χ S x * χ T x) + 0 := by
    funext x
    ring
  rw [h, avg_linear]
  simp only [avg, Finset.sum_const_zero, mul_zero, add_zero]
  change ρ ^ T.card * ip (χ S) (χ T) = _
  rw [chi_orthonormal]

theorem noiseCutProbability_dictator (ρ : ℝ) (i : ι) :
    noiseCutProbability ρ (fun x => x i) (fun y => y i) = (1 - ρ) / 2 := by
  rw [noiseCutProbability_eq_sign]
  have h (x : Ω ι) : χ ({i} : Finset ι) x = sgn (x i) := by simp [χ]
  simp_rw [← h]
  rw [noisePairExpectation_chi_mul]
  simp

theorem noiseAgreementProbability_dictator (ρ : ℝ) (i : ι) :
    noiseAgreementProbability ρ (fun x => x i) (fun y => y i) = (1 + ρ) / 2 := by
  rw [noiseAgreementProbability_eq_one_sub_cut, noiseCutProbability_dictator]
  ring

end

end Boolean.Cube
