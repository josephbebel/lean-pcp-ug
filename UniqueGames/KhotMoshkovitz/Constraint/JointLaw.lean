import UniqueGames.KhotMoshkovitz.Constraint.Test

/-!
# Joint Gaussian law for the Section 5 constraint test

Reference: Khot–Moshkovitz, *Candidate Hard Unique Game*, §5.

The constraint test with parameter `β` perturbs a Gaussian point `x` only in the tested direction
`v` (`constraintPerturb`). For a `±1` assignment `σ` with `m = ⟨σ, v⟩`, this file computes the
law of every linear combination of `⟨σ, x⟩` and `⟨σ, y⟩` (`constraint_projection_law`); the
variance `(r + t)² ‖σ‖² - r t β² m²` comes from a cancellation between the drift and the noise
terms (`constraint_projection_variance`). Consequently the pair `(⟨σ, x⟩, ⟨σ, y⟩)` has the joint
law of the low boundary test with `2α ‖σ‖² = β² m²` (`constraint_pair_law`), and the rejection
probabilities of the real code under the two tests agree (`constraintRejectProb_eq_lowBoundary`).
This is what lets Lemma 5.1 be proved for all `0 < β ≤ 2`.
-/

open MeasureTheory ProbabilityTheory

namespace UniqueGames.KhotMoshkovitz

noncomputable section

/-- For independent standard Gaussian vectors `x, w`, the sum `⟨a, x⟩ + ⟨b, w⟩` is centered
Gaussian with variance `‖a‖² + ‖b‖²`. -/
theorem map_linearForm_prod {n : ℕ} (a b : Fin n → ℝ) :
    ((stdGaussianPi n).prod (stdGaussianPi n)).map
      (fun xw => (∑ i, a i * xw.1 i) + ∑ i, b i * xw.2 i) =
      gaussianReal 0 (linearFormVar a + linearFormVar b) := by
  have ha : ((stdGaussianPi n).prod (stdGaussianPi n)).map
      (fun xw => ∑ i, a i * xw.1 i) = gaussianReal 0 (linearFormVar a) := by
    change (((stdGaussianPi n).prod (stdGaussianPi n)).map
      ((fun x => ∑ i, a i * x i) ∘ Prod.fst)) = _
    rw [← Measure.map_map (measurable_linearForm a) measurable_fst]
    simp [map_linearForm]
  have hb : ((stdGaussianPi n).prod (stdGaussianPi n)).map
      (fun xw => ∑ i, b i * xw.2 i) = gaussianReal 0 (linearFormVar b) := by
    change (((stdGaussianPi n).prod (stdGaussianPi n)).map
      ((fun x => ∑ i, b i * x i) ∘ Prod.snd)) = _
    rw [← Measure.map_map (measurable_linearForm b) measurable_snd]
    simp [map_linearForm]
  have ha_meas : Measurable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) => ∑ i, a i * xw.1 i) :=
    (measurable_linearForm a).comp measurable_fst
  have hb_meas : Measurable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) => ∑ i, b i * xw.2 i) :=
    (measurable_linearForm b).comp measurable_snd
  have ha_law : ProbabilityTheory.HasLaw
      (fun xw : (Fin n → ℝ) × (Fin n → ℝ) => ∑ i, a i * xw.1 i)
      (gaussianReal 0 (linearFormVar a)) ((stdGaussianPi n).prod (stdGaussianPi n)) :=
    ⟨ha_meas.aemeasurable, ha⟩
  have hb_law : ProbabilityTheory.HasLaw
      (fun xw : (Fin n → ℝ) × (Fin n → ℝ) => ∑ i, b i * xw.2 i)
      (gaussianReal 0 (linearFormVar b)) ((stdGaussianPi n).prod (stdGaussianPi n)) :=
    ⟨hb_meas.aemeasurable, hb⟩
  have h := gaussianReal_add_gaussianReal_of_indepFun
    (indepFun_prod (measurable_linearForm a) (measurable_linearForm b)) ha_law hb_law
  simp only [zero_add] at h
  exact h

/-- For a unit vector `v` and `0 ≤ β ≤ 2`, the variances of the `x`- and `w`-coefficient vectors
of `r ⟨σ, x⟩ + t ⟨σ, y⟩` add up to `(r + t)² ‖σ‖² - r t β² m²`, where `m = ⟨σ, v⟩`. -/
theorem constraint_projection_variance {n : ℕ} (v σ : Fin n → ℝ)
    (hv : ((linearFormVar v : NNReal) : ℝ) = 1)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (r t : ℝ) :
    (linearFormVar (fun i => (r + t) * σ i - t * (β ^ 2 / 2) * (∑ l, σ l * v l) * v i) : ℝ) +
      (linearFormVar (fun i => t * noiseCoeff (β ^ 2 / 2) * (∑ l, σ l * v l) * v i) : ℝ) =
      (r + t) ^ 2 * (linearFormVar σ : ℝ) - r * t * β ^ 2 * (∑ l, σ l * v l) ^ 2 := by
  have hb : β ^ 2 ≤ 4 := by nlinarith
  have hc : noiseCoeff (β ^ 2 / 2) ^ 2 = β ^ 2 - (β ^ 2 / 2) ^ 2 := by
    unfold noiseCoeff
    rw [Real.sq_sqrt (by nlinarith [sq_nonneg (β ^ 2)])]
    ring
  set m := ∑ l, σ l * v l with hm
  change (∑ i, ((r + t) * σ i - t * (β ^ 2 / 2) * m * v i) ^ 2) +
      (∑ i, (t * noiseCoeff (β ^ 2 / 2) * m * v i) ^ 2) = _
  have hs :
      (∑ i, ((r + t) * σ i - t * (β ^ 2 / 2) * m * v i) ^ 2) +
      (∑ i, (t * noiseCoeff (β ^ 2 / 2) * m * v i) ^ 2) =
      (r + t) ^ 2 * (∑ i, (σ i) ^ 2) -
      (2 * (r + t) * t * (β ^ 2 / 2) * m) * (∑ i, σ i * v i) +
      (t ^ 2 * ((β ^ 2 / 2) ^ 2 + noiseCoeff (β ^ 2 / 2) ^ 2) * m ^ 2) *
        (∑ i, (v i) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs, hc, ← hm, show (∑ i, (v i) ^ 2) = 1 from hv]
  change _ = (r + t) ^ 2 * (∑ i, (σ i) ^ 2) - r * t * β ^ 2 * m ^ 2
  ring

/-- For a unit vector `v` and `0 ≤ β ≤ 2`, the combination `r ⟨σ, x⟩ + t ⟨σ, y⟩` of the
constraint-test query pair is centered Gaussian with variance `(r + t)² ‖σ‖² - r t β² m²`, where
`m = ⟨σ, v⟩`. -/
theorem constraint_projection_law {n : ℕ} (v σ : Fin n → ℝ)
    (hv : ((linearFormVar v : NNReal) : ℝ) = 1)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (r t : ℝ) :
    ((stdGaussianPi n).prod (stdGaussianPi n)).map
      (fun xw => r * (∑ i, σ i * xw.1 i) +
        t * (∑ i, σ i * constraintPerturb v β xw.1 xw.2 i)) =
      gaussianReal 0 (Real.toNNReal
        ((r + t) ^ 2 * (linearFormVar σ : ℝ) - r * t * β ^ 2 * (∑ l, σ l * v l) ^ 2)) := by
  set m := ∑ l, σ l * v l with hm
  let A : Fin n → ℝ := fun i => (r + t) * σ i - t * (β ^ 2 / 2) * m * v i
  let B : Fin n → ℝ := fun i => t * noiseCoeff (β ^ 2 / 2) * m * v i
  have hproj : (fun xw : (Fin n → ℝ) × (Fin n → ℝ) =>
      r * (∑ i, σ i * xw.1 i) +
        t * (∑ i, σ i * constraintPerturb v β xw.1 xw.2 i)) =
      (fun xw => (∑ i, A i * xw.1 i) + ∑ i, B i * xw.2 i) := by
    funext xw
    rw [linearForm_constraintPerturb, ← hm]
    dsimp only [A, B]
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [hproj, map_linearForm_prod]
  congr 1
  have hvar := constraint_projection_variance v σ hv hβ0 hβ2 r t
  rw [← hm] at hvar
  change (linearFormVar A : ℝ) + (linearFormVar B : ℝ) = _ at hvar
  rw [← hvar, ← NNReal.coe_add, Real.toNNReal_coe]

/-- If `0 ≤ α ≤ 2` and `2α ‖σ‖² = β² ⟨σ, v⟩²`, then `(⟨σ, x⟩, ⟨σ, y⟩)` for the constraint-test
query pair has the same joint law as `(⟨σ, x⟩, (1 - α) ⟨σ, x⟩ + √(2α - α²) ⟨σ, w⟩)`, the pair of
the low boundary test with parameter `α`. -/
theorem constraint_pair_law {n : ℕ} (v σ : Fin n → ℝ)
    (hv : ((linearFormVar v : NNReal) : ℝ) = 1)
    {β α : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    (hα0 : 0 ≤ α) (hα2 : α ≤ 2)
    (hscale : 2 * α * (linearFormVar σ : ℝ) = β ^ 2 * (∑ l, σ l * v l) ^ 2) :
    ((stdGaussianPi n).prod (stdGaussianPi n)).map
      (fun xw => ((∑ i, σ i * xw.1 i),
        ∑ i, σ i * constraintPerturb v β xw.1 xw.2 i)) =
    ((stdGaussianPi n).prod (stdGaussianPi n)).map
      (fun xw => ((∑ i, σ i * xw.1 i),
        (1 - α) * (∑ i, σ i * xw.1 i) + noiseCoeff α * (∑ i, σ i * xw.2 i))) := by
  have hT : Measurable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) =>
      ∑ i, σ i * constraintPerturb v β xw.1 xw.2 i) := by
    simp_rw [linearForm_constraintPerturb]
    exact ((measurable_fstLinear σ).sub
      ((measurable_fstLinear (fun i => (∑ l, σ l * v l) * v i)).const_mul _)).add
      ((measurable_sndLinear (fun i => (∑ l, σ l * v l) * v i)).const_mul _)
  have hP : Measurable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) =>
      ((∑ i, σ i * xw.1 i), ∑ i, σ i * constraintPerturb v β xw.1 xw.2 i)) :=
    (measurable_fstLinear σ).prodMk hT
  have hQ : Measurable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) =>
      ((∑ i, σ i * xw.1 i),
        (1 - α) * (∑ i, σ i * xw.1 i) + noiseCoeff α * (∑ i, σ i * xw.2 i))) :=
    (measurable_fstLinear σ).prodMk
    (((measurable_fstLinear σ).const_mul (1 - α)).add
      ((measurable_sndLinear σ).const_mul (noiseCoeff α)))
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
  congr 1
  rw [Measure.map_map L.measurable hP, Measure.map_map L.measurable hQ]
  have hL : ∀ z : ℝ × ℝ, L z = L (1, 0) * z.1 + L (0, 1) * z.2 := by
    intro z
    calc
      L z = L (z.1 • (1, 0) + z.2 • (0, 1)) := by
        congr 1
        ext <;> simp
      _ = _ := by
        rw [map_add, map_smul, map_smul]
        simp only [smul_eq_mul]
        ring
  change ((stdGaussianPi n).prod (stdGaussianPi n)).map
    (fun xw => L ((∑ i, σ i * xw.1 i),
      ∑ i, σ i * constraintPerturb v β xw.1 xw.2 i)) = _
  conv_lhs =>
    arg 1
    intro xw
    rw [hL]
  conv_rhs =>
    arg 1
    intro xw
    rw [Function.comp_apply, hL]
  rw [constraint_projection_law v σ hv hβ0 hβ2]
  set r := L (1, 0)
  set t := L (0, 1)
  have hsum : (fun xw : (Fin n → ℝ) × (Fin n → ℝ) =>
      r * (∑ i, σ i * xw.1 i) +
        t * ((1 - α) * (∑ i, σ i * xw.1 i) + noiseCoeff α * (∑ i, σ i * xw.2 i))) =
      (fun xw => (∑ i, ((r + t * (1 - α)) * σ i) * xw.1 i) +
        ∑ i, (t * noiseCoeff α * σ i) * xw.2 i) := by
    funext xw
    simp only [mul_assoc, ← Finset.mul_sum]
    ring
  rw [hsum, map_linearForm_prod]
  congr 1
  have hc : noiseCoeff α ^ 2 = 2 * α - α ^ 2 := by
    unfold noiseCoeff
    rw [Real.sq_sqrt (by nlinarith)]
    ring
  have hvar : (linearFormVar (fun i => (r + t * (1 - α)) * σ i) : ℝ) +
      (linearFormVar (fun i => t * noiseCoeff α * σ i) : ℝ) =
      (r + t) ^ 2 * (linearFormVar σ : ℝ) - r * t * β ^ 2 * (∑ l, σ l * v l) ^ 2 := by
    rw [linearFormVar_smul, linearFormVar_smul, mul_pow, hc]
    calc
      _ = (r + t) ^ 2 * (linearFormVar σ : ℝ) -
          r * t * (2 * α * (linearFormVar σ : ℝ)) := by ring
      _ = _ := by rw [hscale]; ring
  rw [← hvar, ← NNReal.coe_add, Real.toNNReal_coe]

/-- Under the hypotheses of `constraint_pair_law`, the real code `realCode σ` has the same
rejection probability under the constraint test with parameter `β` as under the low boundary
test with parameter `α`. -/
theorem constraintRejectProb_eq_lowBoundary {n : ℕ} (v σ : Fin n → ℝ)
    (hv : ((linearFormVar v : NNReal) : ℝ) = 1)
    {β α : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    (hα0 : 0 ≤ α) (hα2 : α ≤ 2)
    (hscale : 2 * α * (linearFormVar σ : ℝ) = β ^ 2 * (∑ l, σ l * v l) ^ 2) :
    constraintRejectProb n v β (realCode σ) =
      lowBoundaryRejectProb n α (realCode σ) := by
  have hT : Measurable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) =>
      ∑ i, σ i * constraintPerturb v β xw.1 xw.2 i) := by
    simp_rw [linearForm_constraintPerturb]
    exact ((measurable_fstLinear σ).sub
      ((measurable_fstLinear (fun i => (∑ l, σ l * v l) * v i)).const_mul _)).add
      ((measurable_sndLinear (fun i => (∑ l, σ l * v l) * v i)).const_mul _)
  have hP : Measurable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) =>
      ((∑ i, σ i * xw.1 i), ∑ i, σ i * constraintPerturb v β xw.1 xw.2 i)) :=
    (measurable_fstLinear σ).prodMk hT
  have hQ : Measurable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) =>
      ((∑ i, σ i * xw.1 i),
        (1 - α) * (∑ i, σ i * xw.1 i) + noiseCoeff α * (∑ i, σ i * xw.2 i))) :=
    (measurable_fstLinear σ).prodMk
    (((measurable_fstLinear σ).const_mul (1 - α)).add
      ((measurable_sndLinear σ).const_mul (noiseCoeff α)))
  have hF : Measurable (fun z : ℝ × ℝ => interval z.1 * interval z.2) :=
    (measurable_interval.comp measurable_fst).mul (measurable_interval.comp measurable_snd)
  have hi := congrArg (fun μ : Measure (ℝ × ℝ) =>
      ∫ z, interval z.1 * interval z.2 ∂μ)
    (constraint_pair_law v σ hv hβ0 hβ2 hα0 hα2 hscale)
  rw [integral_map hP.aemeasurable hF.aestronglyMeasurable,
    integral_map hQ.aemeasurable hF.aestronglyMeasurable] at hi
  unfold constraintRejectProb lowBoundaryRejectProb correlatedRejectProb
  rw [gaussianNoiseStability_eq_prod_integral n (1 - α) (realCode σ)
    (measurable_interval.comp (measurable_linearForm σ))]
  congr 2
  change (∫ xw, interval (∑ i, σ i * xw.1 i) *
      interval (∑ i, σ i * constraintPerturb v β xw.1 xw.2 i)
      ∂((stdGaussianPi n).prod (stdGaussianPi n))) = _
  rw [hi]
  apply integral_congr_ae
  filter_upwards [] with xw
  unfold realCode
  congr 2
  unfold noiseCoeff
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1 <;> rw [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

end

end UniqueGames.KhotMoshkovitz
