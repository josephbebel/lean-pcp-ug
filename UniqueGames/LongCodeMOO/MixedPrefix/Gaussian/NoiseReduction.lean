import UniqueGames.LongCodeMOO.MixedPrefix.Gaussian.L2Reduction

/-!
# The `L² → L³` finite-Hermite bound from the noise form

This file derives the `L² → L³` bound `E|P|³ ≤ (2√2)^D (E P²)^{3/2}` for finite Hermite sums
`P` of degree at most `D` from the noise form of `(2, 3, 1/√2)`-hypercontractivity of Gaussian
space: the sum with coefficients damped by `(1/√2)^{|α|}` has `L³` norm at most the `L²` norm of
the undamped sum.

Applying the noise form to the coefficients rescaled by `(√2)^{|α|}` recovers `P` on the left,
and on the right the rescaling multiplies the coefficient mass by at most `2^D`, which yields
the constant `(2^D)^{3/2} = (2√2)^D`.
-/

namespace UniqueGames
section

open scoped BigOperators
open MeasureTheory Gaussian

noncomputable section

/-- The noise form of `(2, 3, 1/√2)`-hypercontractivity for finite Hermite sums with distinct
multi-indices: the sum with coefficients `(1/√2)^{|α_i|} c_i` has Gaussian third absolute
moment at most `(E P²)^{3/2}`, where `P = ∑ c_i H_{α_i}`. -/
def MooGaussianFiniteHermiteNoiseHypercontractiveSqrtTwo : Prop :=
  ∀ {n : ℕ} {ι : Type*} [Fintype ι],
    ∀ s : Finset ι, ∀ α : ι → Fin n → ℕ, ∀ c : ι → ℝ,
      Set.InjOn α (↑s : Set ι) →
      Gaussian.gaussianMean n (fun z =>
        |mooFiniteHermiteSum (n := n) s α
          (fun i => ((1 / Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α i)) * c i) z| ^ (3 : ℕ))
        ≤
      (Gaussian.gaussianMean n (fun z => (mooFiniteHermiteSum (n := n) s α c z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ)

/-- The noise form of `(2, 3, 1/√2)`-hypercontractivity specialized to the finite Hermite
support and multi-indices of the Gaussian last-coordinate block, for arbitrary coefficients `c`.
-/
def MooUniformQaryGaussianLastCoordFiniteHermiteNoiseHypercontractiveSqrtTwo
    (q : ℕ) [NeZero q] : Prop :=
  ∀ {R : ℕ} [NeZero R], ∀ d : ℕ, ∀ i : Fin R,
    ∀ c : longCodeCanonicalGaussianIndex (q := q) (R := R) d → ℝ,
    let n := longCodeCanonicalGaussianDim (q := q) (R := R) d
    let s := longCodeCanonicalGaussianLastCoordBlockSupport (q := q) (R := R) d i
    let α := longCodeCanonicalGaussianLastCoordBlockMultiIndex (q := q) (R := R) d
    Gaussian.gaussianMean n (fun z =>
      |mooFiniteHermiteSum (n := n) s α
        (fun j => ((1 / Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α j)) * c j) z| ^ (3 : ℕ))
      ≤
    (Gaussian.gaussianMean n (fun z => (mooFiniteHermiteSum (n := n) s α c z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ)

/-- Damping by `(1/√2)^{|α|}` undoes rescaling by `(√2)^{|α|}`. -/
lemma mooFiniteHermiteSum_rescale_sqrtTwo_cancel
    {n : ℕ} {ι : Type*} [Fintype ι]
    (s : Finset ι) (α : ι → Fin n → ℕ) (c : ι → ℝ) :
    mooFiniteHermiteSum (n := n) s α
      (fun i => ((1 / Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α i)) *
        ((Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α i) * c i))
      =
    mooFiniteHermiteSum (n := n) s α c := by
  funext z
  unfold mooFiniteHermiteSum
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hsqrt2_ne : (Real.sqrt 2 : ℝ) ≠ 0 := by
    exact ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hpow_cancel :
      ((1 / Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α i)) *
        (Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α i) = 1 := by
    rw [← mul_pow]
    have hmul : (1 / Real.sqrt 2 : ℝ) * Real.sqrt 2 = 1 := by
      field_simp [hsqrt2_ne]
    rw [hmul, one_pow]
  calc
    (((1 / Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α i)) *
        ((Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α i) * c i)) *
      hermiteNormalizedMulti (n := n) (α i) z
        =
    ((((1 / Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α i)) *
        (Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α i)) * c i) *
      hermiteNormalizedMulti (n := n) (α i) z := by ring
    _ = c i * hermiteNormalizedMulti (n := n) (α i) z := by
      rw [hpow_cancel, one_mul]

/-- Rescaling coefficients by `(√2)^{|α_i|}`, with all degrees at most `D`, multiplies the
coefficient square sum by at most `2^D`. -/
lemma sum_sq_rescale_sqrtTwo_le
    {n : ℕ} {ι : Type*} [Fintype ι]
    (D : ℕ) (s : Finset ι) (α : ι → Fin n → ℕ) (c : ι → ℝ)
    (hdeg : ∀ i ∈ s, multiDegree (n := n) (α i) ≤ D) :
    Finset.sum s (fun i => (((Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α i)) * c i) ^ (2 : ℕ))
      ≤
    (2 : ℝ) ^ D * Finset.sum s (fun i => (c i) ^ (2 : ℕ)) := by
  calc
    Finset.sum s (fun i => (((Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α i)) * c i) ^ (2 : ℕ))
      =
    Finset.sum s (fun i => ((Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α i)) ^ (2 : ℕ) * (c i) ^ (2 : ℕ)) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        ring
    _ ≤ Finset.sum s (fun i => (2 : ℝ) ^ D * (c i) ^ (2 : ℕ)) := by
        refine Finset.sum_le_sum ?_
        intro i hi
        have hdeg_i := hdeg i hi
        have hpow_le :
            ((Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α i)) ^ (2 : ℕ) ≤ (2 : ℝ) ^ D := by
          have hsqpow : (Real.sqrt 2 : ℝ) ^ (2 : ℕ) = 2 := by
            simp [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by positivity)]
          calc
            ((Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α i)) ^ (2 : ℕ)
              = (2 : ℝ) ^ multiDegree (n := n) (α i) := by
                  rw [← pow_mul, Nat.mul_comm, pow_mul, hsqpow]
            _ ≤ (2 : ℝ) ^ D := by
                  exact pow_le_pow_right₀ (by norm_num) hdeg_i
        nlinarith [pow_two_nonneg (c i)]
    _ = (2 : ℝ) ^ D * Finset.sum s (fun i => (c i) ^ (2 : ℕ)) := by
        rw [Finset.mul_sum]

lemma two_rpow_threeHalves :
    (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
  rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num]
  rw [Real.rpow_add (by norm_num : 0 < (2 : ℝ)) 1 (1 / 2 : ℝ)]
  rw [Real.rpow_one, Real.sqrt_eq_rpow]

lemma two_natPow_rpow_threeHalves (D : ℕ) :
    ((2 : ℝ) ^ D) ^ (3 / 2 : ℝ) = (2 * Real.sqrt 2) ^ D := by
  calc
    ((2 : ℝ) ^ D) ^ (3 / 2 : ℝ)
        = ((2 : ℝ) ^ (D : ℝ)) ^ (3 / 2 : ℝ) := by
            rw [Real.rpow_natCast]
    _ = (2 : ℝ) ^ ((D : ℝ) * (3 / 2 : ℝ)) := by
          rw [Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
    _ = (2 : ℝ) ^ ((3 / 2 : ℝ) * D) := by ring_nf
    _ = ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ D := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
    _ = (2 * Real.sqrt 2) ^ D := by
          rw [two_rpow_threeHalves]

lemma gaussianMean_abs_mooFiniteHermiteSum_noiseScaled_pow_three_le
    {n : ℕ} {ι : Type*} [Fintype ι]
    (s : Finset ι) (α : ι → Fin n → ℕ) (c : ι → ℝ)
    (hNoise :
      Gaussian.gaussianMean n (fun z =>
        |mooFiniteHermiteSum (n := n) s α
          (fun j => ((1 / Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α j)) * c j) z| ^ (3 : ℕ))
        ≤
      (Gaussian.gaussianMean n (fun z => (mooFiniteHermiteSum (n := n) s α c z) ^ (2 : ℕ))) ^
        (3 / 2 : ℝ)) :
    Gaussian.gaussianMean n (fun z =>
      |mooFiniteHermiteSum (n := n) s α
        (fun j => ((1 / Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α j)) * c j) z| ^ (3 : ℕ))
      ≤
    (Gaussian.gaussianMean n (fun z => (mooFiniteHermiteSum (n := n) s α c z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  exact hNoise

/-- The noise form, applied to all coefficient vectors, gives
`E|P|³ ≤ (2√2)^D (E P²)^{3/2}` for a finite Hermite sum `P` of degree at most `D` with distinct
multi-indices. -/
lemma gaussianMean_abs_mooFiniteHermiteSum_pow_three_le_paperBound_of_noiseSqrtTwo
    {n : ℕ} {ι : Type*} [Fintype ι]
    (D : ℕ) (s : Finset ι) (α : ι → Fin n → ℕ) (c : ι → ℝ)
    (hdeg : ∀ i ∈ s, multiDegree (n := n) (α i) ≤ D)
    (hinj : Set.InjOn α (↑s : Set ι))
    (hNoise :
      ∀ c : ι → ℝ,
        Gaussian.gaussianMean n (fun z =>
          |mooFiniteHermiteSum (n := n) s α
            (fun j => ((1 / Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α j)) * c j) z| ^ (3 : ℕ))
          ≤
        (Gaussian.gaussianMean n (fun z => (mooFiniteHermiteSum (n := n) s α c z) ^ (2 : ℕ))) ^
          (3 / 2 : ℝ)) :
    Gaussian.gaussianMean n (fun z => |mooFiniteHermiteSum (n := n) s α c z| ^ (3 : ℕ))
      ≤
    (2 * Real.sqrt 2) ^ D *
      (Gaussian.gaussianMean n (fun z => (mooFiniteHermiteSum (n := n) s α c z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  let c' : ι → ℝ := fun j => (Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α j) * c j
  have hNoiseScaled :
      Gaussian.gaussianMean n (fun z =>
        |mooFiniteHermiteSum (n := n) s α
          (fun j => ((1 / Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α j)) * c' j) z| ^ (3 : ℕ))
        ≤
      (Gaussian.gaussianMean n (fun z => (mooFiniteHermiteSum (n := n) s α c' z) ^ (2 : ℕ))) ^
        (3 / 2 : ℝ) := by
    exact hNoise c'
  have hmain :
      Gaussian.gaussianMean n (fun z =>
        |mooFiniteHermiteSum (n := n) s α
          (fun j => ((1 / Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α j)) * c' j) z| ^ (3 : ℕ))
        ≤
      (Gaussian.gaussianMean n (fun z => (mooFiniteHermiteSum (n := n) s α c' z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
    exact gaussianMean_abs_mooFiniteHermiteSum_noiseScaled_pow_three_le
      (s := s) (α := α) (c := c') hNoiseScaled
  have hleft :
      Gaussian.gaussianMean n (fun z =>
        |mooFiniteHermiteSum (n := n) s α
          (fun j => ((1 / Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α j)) * c' j) z| ^ (3 : ℕ))
        =
      Gaussian.gaussianMean n (fun z => |mooFiniteHermiteSum (n := n) s α c z| ^ (3 : ℕ)) := by
    congr 1
    funext z
    rw [show
      (fun j => ((1 / Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α j)) * c' j)
        =
      (fun j => ((1 / Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α j)) *
        ((Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α j) * c j)) by
      funext j
      simp [c']]
    rw [mooFiniteHermiteSum_rescale_sqrtTwo_cancel (n := n) s α c]
  rw [hleft] at hmain
  have hsumsq :
      Gaussian.gaussianMean n (fun z => (mooFiniteHermiteSum (n := n) s α c' z) ^ (2 : ℕ))
        =
      Finset.sum s (fun j => (c' j) ^ (2 : ℕ)) := by
    exact gaussianMean_sq_mooFiniteHermiteSum (n := n) s α c' hinj
  rw [hsumsq] at hmain
  have hsq :
      Gaussian.gaussianMean n (fun z => (mooFiniteHermiteSum (n := n) s α c z) ^ (2 : ℕ))
        =
      Finset.sum s (fun j => (c j) ^ (2 : ℕ)) := by
    exact gaussianMean_sq_mooFiniteHermiteSum (n := n) s α c hinj
  calc
    Gaussian.gaussianMean n (fun z => |mooFiniteHermiteSum (n := n) s α c z| ^ (3 : ℕ))
      ≤ (Finset.sum s (fun j => (c' j) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := hmain
    _ ≤ ((2 : ℝ) ^ D * Finset.sum s (fun j => (c j) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
        have hs_le := sum_sq_rescale_sqrtTwo_le (n := n) D s α c hdeg
        exact Real.rpow_le_rpow (by positivity) hs_le (by positivity)
    _ =
      (2 * Real.sqrt 2) ^ D * (Finset.sum s (fun j => (c j) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
        have htwo_nonneg : (0 : ℝ) ≤ 2 := by norm_num
        rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun j hj => by positivity)]
        rw [two_natPow_rpow_threeHalves]
    _ =
      (2 * Real.sqrt 2) ^ D *
        (Gaussian.gaussianMean n (fun z => (mooFiniteHermiteSum (n := n) s α c z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
      rw [hsq]

/-- The noise form on the last-coordinate block implies the `L² → L³` inequality
`MooUniformQaryGaussianLastCoordFiniteHermiteL2Hypercontractive q`. -/
theorem mooUniformQaryGaussianLastCoordFiniteHermiteL2Hypercontractive_of_noiseSqrtTwo
    {q : ℕ} [NeZero q]
    (hNoise : MooUniformQaryGaussianLastCoordFiniteHermiteNoiseHypercontractiveSqrtTwo q) :
    MooUniformQaryGaussianLastCoordFiniteHermiteL2Hypercontractive q := by
  intro R _ d i h
  let n := longCodeCanonicalGaussianDim (q := q) (R := R) d
  let s := longCodeCanonicalGaussianLastCoordBlockSupport (q := q) (R := R) d i
  let α := longCodeCanonicalGaussianLastCoordBlockMultiIndex (q := q) (R := R) d
  let c := longCodeCanonicalGaussianLastCoordBlockCoeff (q := q) (R := R) d h
  let c' : _ := fun j => (Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α j) * c j
  have hinj : Set.InjOn α (↑s : Set _) := by
    exact longCodeCanonicalGaussianLastCoordBlock_multiIndex_injOn
      (q := q) (R := R) d i
  have hdeg :
      ∀ v ∈ s, multiDegree (n := n) (α v) ≤ d := by
    intro v hv
    exact longCodeCanonicalGaussianLastCoordBlock_degreeBound
      (q := q) (R := R) d i v hv
  have hNoiseLocal :
      ∀ c0 : longCodeCanonicalGaussianIndex (q := q) (R := R) d → ℝ,
        Gaussian.gaussianMean n (fun z =>
          |mooFiniteHermiteSum (n := n) s α
            (fun j => ((1 / Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α j)) * c0 j) z| ^ (3 : ℕ))
          ≤
        (Gaussian.gaussianMean n (fun z => (mooFiniteHermiteSum (n := n) s α c0 z) ^ (2 : ℕ))) ^
          (3 / 2 : ℝ) := by
    intro c0
    exact hNoise d i c0
  have hmain :
      Gaussian.gaussianMean n (fun z => |mooFiniteHermiteSum (n := n) s α c z| ^ (3 : ℕ))
        ≤
      (2 * Real.sqrt 2) ^ d *
        (Gaussian.gaussianMean n (fun z => (mooFiniteHermiteSum (n := n) s α c z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
    exact gaussianMean_abs_mooFiniteHermiteSum_pow_three_le_paperBound_of_noiseSqrtTwo
      (D := d) (s := s) (α := α) (c := c) hdeg hinj hNoiseLocal
  calc
    Gaussian.gaussianMean n
      (fun z =>
        |longCodeCanonicalGaussianLastCoordFiniteHermiteSum (q := q) (R := R) d i h z| ^ (3 : ℕ))
      =
    Gaussian.gaussianMean n (fun z => |mooFiniteHermiteSum (n := n) s α c z| ^ (3 : ℕ)) := by
        rw [longCodeCanonicalGaussianLastCoordFiniteHermiteSum_eq_mooFiniteHermiteSum
          (q := q) (R := R) d i h]
    _ ≤
      (2 * Real.sqrt 2) ^ d *
        (Gaussian.gaussianMean n (fun z =>
          (longCodeCanonicalGaussianLastCoordFiniteHermiteSum
            (q := q) (R := R) d i h z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
        rw [longCodeCanonicalGaussianLastCoordFiniteHermiteSum_eq_mooFiniteHermiteSum
          (q := q) (R := R) d i h]
        exact hmain

end

end
end UniqueGames
