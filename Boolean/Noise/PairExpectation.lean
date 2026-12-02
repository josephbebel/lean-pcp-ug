import Boolean.Fourier.LowDegreeConsistency
import Boolean.Noise.Kernel

/-!
# Expectation over a correlated pair on the Boolean cube

Independent flips applied to a uniform starting point give two uniform
marginals and a symmetric pair law. For a product of two functions, the
expectation is their Fourier inner product weighted by the noise eigenvalues.
-/

namespace Boolean.Cube

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Expectation over a uniform starting point and its independently flipped copy. -/
def noisePairExpectation (ρ : ℝ) (F : Ω ι → Ω ι → ℝ) : ℝ :=
  avg (fun x => Tρ ρ (F x) x)

theorem noisePairExpectation_eq_sum (ρ : ℝ) (F : Ω ι → Ω ι → ℝ) :
    noisePairExpectation ρ F =
      avg (fun x => ∑ z : Ω ι, flipKern ρ z * F x (xorPt x z)) := by
  unfold noisePairExpectation
  congr 1
  funext x
  exact Tρ_eq_flipKern ρ (F x) x

theorem noisePairExpectation_nonneg {ρ : ℝ} (hρ : |ρ| ≤ 1) {F : Ω ι → Ω ι → ℝ}
    (hF : ∀ x y, 0 ≤ F x y) : 0 ≤ noisePairExpectation ρ F := by
  rw [noisePairExpectation_eq_sum]
  unfold avg
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun x _ =>
      Finset.sum_nonneg fun z _ => mul_nonneg (flipKern_nonneg hρ z) (hF x _))

theorem noisePairExpectation_linear (ρ a : ℝ) (F G : Ω ι → Ω ι → ℝ) :
    noisePairExpectation ρ (fun x y => a * F x y + G x y) =
      a * noisePairExpectation ρ F + noisePairExpectation ρ G := by
  simp only [noisePairExpectation_eq_sum]
  rw [← avg_linear]
  congr 1
  funext x
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

/-- Swapping the two correlated points preserves the expectation. -/
theorem noisePairExpectation_swap (ρ : ℝ) (F : Ω ι → Ω ι → ℝ) :
    noisePairExpectation ρ (fun x y => F y x) = noisePairExpectation ρ F := by
  simp only [noisePairExpectation_eq_sum, avg]
  congr 1
  calc
    (∑ x : Ω ι, ∑ z : Ω ι, flipKern ρ z * F (xorPt x z) x) =
        ∑ z : Ω ι, ∑ x : Ω ι, flipKern ρ z * F (xorPt x z) x := Finset.sum_comm
    _ = ∑ z : Ω ι, ∑ x : Ω ι, flipKern ρ z * F x (xorPt x z) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      have h : Function.Involutive (fun x => xorPt x z) := fun x => xorPt_xorPt_right x z
      exact Fintype.sum_bijective _ h.bijective _ _ (fun x => by simp)
    _ = ∑ x : Ω ι, ∑ z : Ω ι, flipKern ρ z * F x (xorPt x z) := Finset.sum_comm

@[simp] theorem noisePairExpectation_left (ρ : ℝ) (f : Ω ι → ℝ) :
    noisePairExpectation ρ (fun x _ => f x) = avg f := by
  simp [noisePairExpectation_eq_sum, ← Finset.sum_mul, sum_flipKern]

@[simp] theorem noisePairExpectation_right (ρ : ℝ) (f : Ω ι → ℝ) :
    noisePairExpectation ρ (fun _ y => f y) = avg f :=
  (noisePairExpectation_swap ρ (fun x _ => f x)).trans (noisePairExpectation_left ρ f)

@[simp] theorem noisePairExpectation_const (ρ a : ℝ) :
    noisePairExpectation (ι := ι) ρ (fun _ _ => a) = a := by
  rw [noisePairExpectation_left]
  simp [avg, nsmul_eq_mul]

/-- The Fourier expansion of the expectation of a product under Boolean noise. -/
theorem noisePairExpectation_mul_eq_sum (ρ : ℝ) (f g : Ω ι → ℝ) :
    noisePairExpectation ρ (fun x y => f x * g y) =
      ∑ S : Finset ι, ρ ^ S.card * fhat f S * fhat g S := by
  unfold noisePairExpectation
  simp_rw [Tρ_const_mul]
  change ip f (Tρ ρ g) = _
  rw [ip_eq_sum_fhat_mul]
  simp_rw [fhat_Tρ]
  exact Finset.sum_congr rfl fun S _ => by ring

/-- Noise stability is the expectation of the product of the two evaluations. -/
theorem noisePairExpectation_mul_self (ρ : ℝ) (f : Ω ι → ℝ) :
    noisePairExpectation ρ (fun x y => f x * f y) = noiseStability ρ f := by
  rw [noisePairExpectation_mul_eq_sum, noiseStability]
  exact Finset.sum_congr rfl fun S _ => by ring

end

end Boolean.Cube
