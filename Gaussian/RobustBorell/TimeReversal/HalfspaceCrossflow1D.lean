import Gaussian.RobustBorell.TimeReversal.NormNoiseSens.Sharp

/-!
# Time reversal: 1D reduction for crossflow between parallel halfspaces

An analytic ingredient of the normalized noise-sensitivity lemma and the small-`s` proposition
of Mossel–Neeman: for two parallel halfspaces `B, B'` (same normal `a`), the crossflow quantity

`E[ 1_B(X) * P_t 1_{B'}(X) ]`

reduces to a one-dimensional integral under the pushforward of `γⁿ` by the linear functional
`x ↦ ⟨a,x⟩`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

/--
One-dimensional reduction of the crossflow between parallel halfspaces: for a unit vector `a`,
thresholds `b, c` and `t > 0`, `E[1_{⟨a,X⟩ ≥ b} · P_t 1_{⟨a,·⟩ ≥ c}(X)]` equals
`∫ 1_{u ≥ b} Φ(k_t t · u - c / √(1 - e^{-2t})) dN(0,1)(u)`.

The proof uses the halfspace OU formula
`P_t 1_{⟨a,·⟩ ≥ c} (x) = Φ(k_t t · ⟨a,x⟩ - c / √(1 - e^{-2t}))` and the fact that `⟨a, X⟩` is
standard normal.
-/
lemma gaussianMean_halfspace_mul_ornsteinUhlenbeck'_halfspace_eq_integral_1d
    (a : Fin n → ℝ) (ha_norm : ∑ i : Fin n, (a i) ^ 2 = 1)
    (b c t : ℝ) (ht : 0 < t) :
    gaussianMean n (fun x : Rn(n) =>
        gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b} x *
          ornsteinUhlenbeck' n t
            (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ c}) x) =
      ∫ u : ℝ,
        (if u ≥ b then (1 : ℝ) else 0) *
          stdNormalCDF
            (k_t t * u - c * (1 / Real.sqrt (1 - Real.exp (-2 * t)))) ∂(gaussianReal 0 1) := by
  classical
  -- Work with the definitional measure used by `gaussianMean`.
  let γn : MeasureTheory.Measure (Rn(n)) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let L : Rn(n) → ℝ := Gaussian.linearFunctional a
  have hL_meas : Measurable L := Gaussian.linearFunctional_measurable a
  have h_map : Measure.map L γn = gaussianReal 0 1 := by
    simpa [γn, gaussianPi] using (Gaussian.gaussianPi_map_linearFunctional (n := n) a ha_norm)

  -- Rewrite the integrand as a function of `L x`.
  have hOU :
      (fun x : Rn(n) =>
          ornsteinUhlenbeck' n t
            (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ c}) x) =
        fun x =>
          stdNormalCDF (k_t t * L x - c * (1 / Real.sqrt (1 - Real.exp (-2 * t)))) := by
    funext x
    simpa [L, Gaussian.linearFunctional] using
      (ornsteinUhlenbeck'_halfspace_eq_stdNormalCDF (n := n) a ha_norm c t ht x)

  have hInd :
      (fun x : Rn(n) =>
          gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b} x) =
        fun x => if L x ≥ b then (1 : ℝ) else 0 := by
    funext x
    by_cases hx : (∑ i : Fin n, a i * x i ≥ b)
    · have : L x ≥ b := by
        simpa [L, Gaussian.linearFunctional, Finset.sum_mul] using hx
      simp [gaussianIndicator, setIndicator', hx, this, L]
    · have : ¬L x ≥ b := by
        intro hLx
        apply hx
        simpa [L, Gaussian.linearFunctional, Finset.sum_mul] using hLx
      simp [gaussianIndicator, setIndicator', hx, this, L]

  -- Use the pushforward along `L` to reduce the integral to `gaussianReal 0 1`.
  unfold gaussianMean
  change
    (∫ x : Rn(n),
        gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b} x *
          ornsteinUhlenbeck' n t
            (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ c}) x ∂γn) =
      ∫ u : ℝ,
        (if u ≥ b then (1 : ℝ) else 0) *
          stdNormalCDF
            (k_t t * u - c * (1 / Real.sqrt (1 - Real.exp (-2 * t)))) ∂(gaussianReal 0 1)
  -- rewrite the integrand into `F (L x)`
  have hF :
      (fun x : Rn(n) =>
          gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b} x *
            ornsteinUhlenbeck' n t
              (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ c}) x) =
        fun x =>
          (if L x ≥ b then (1 : ℝ) else 0) *
            stdNormalCDF (k_t t * L x - c * (1 / Real.sqrt (1 - Real.exp (-2 * t)))) := by
    funext x
    simp [hInd, hOU, L]

  -- Apply `integral_map`.
  have hmeas_F :
      Measurable (fun u : ℝ =>
        (if u ≥ b then (1 : ℝ) else 0) *
          stdNormalCDF (k_t t * u - c * (1 / Real.sqrt (1 - Real.exp (-2 * t))))) := by
    -- measurability of the `if` indicator and of the affine/CDF term
    have h_if : Measurable fun u : ℝ => (if u ≥ b then (1 : ℝ) else 0) := by
      refine Measurable.ite ?_ measurable_const measurable_const
      simpa [Set.Ici, ge_iff_le] using (measurableSet_Ici : MeasurableSet (Set.Ici b))
    have h_aff : Measurable fun u : ℝ =>
        k_t t * u - c * (1 / Real.sqrt (1 - Real.exp (-2 * t))) := by
      exact (measurable_const.mul measurable_id).sub measurable_const
    exact h_if.mul (stdNormalCDF_continuous.measurable.comp h_aff)

  -- Express the original integral as `∫ u, F u` under the pushforward.
  have hpush :
      (∫ x : Rn(n),
          (if L x ≥ b then (1 : ℝ) else 0) *
            stdNormalCDF (k_t t * L x - c * (1 / Real.sqrt (1 - Real.exp (-2 * t)))) ∂γn) =
        ∫ u : ℝ,
          (if u ≥ b then (1 : ℝ) else 0) *
            stdNormalCDF (k_t t * u - c * (1 / Real.sqrt (1 - Real.exp (-2 * t))))
          ∂(Measure.map L γn) := by
    -- `integral_map` needs a.e. measurability of `L` and strong measurability of the integrand.
    simpa using
      (MeasureTheory.integral_map hL_meas.aemeasurable
        (hmeas_F.aestronglyMeasurable)
        (μ := γn)
        (f := fun u : ℝ =>
          (if u ≥ b then (1 : ℝ) else 0) *
            stdNormalCDF (k_t t * u - c * (1 / Real.sqrt (1 - Real.exp (-2 * t)))))).symm

  -- Avoid rewriting `((if _ then 1 else 0) * g)` into an `ite` so `hpush` matches syntactically.
  simp only [hF]
  -- Move to the pushforward measure `map L γⁿ`.
  rw [hpush]
  -- Replace `map L γⁿ` by the standard Gaussian.
  simp [h_map]

end

end Gaussian.RobustBorell
