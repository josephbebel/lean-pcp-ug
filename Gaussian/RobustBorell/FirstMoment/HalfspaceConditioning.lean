import Gaussian.RobustBorell.FirstMoment.HalfspaceLayerCake

/-!
# First moments of the Ornstein–Uhlenbeck coupling via conditioning

For `Y = ρx + σZ` with `Z` standard Gaussian on `ℝⁿ` (`ρ = e^{-t}`, `σ = √(1-e^{-2t})`) and a
`[0,1]`-valued `g`, this file bounds the first moments `E[g(Y)·Zᵢ]` by the Gaussian isoperimetric
profile `I(P_t g(x))`. The proof conditions on all coordinates but one (the resampling identity
for product Gaussians, `gaussianPi_resampling`), applies the one-dimensional bound
`|∫ s·h(s) dγ(s)| ≤ I(∫ h dγ)` to each conditional function, and finishes with Jensen's
inequality for the concave profile `I`.

## Main results

* `abs_nDimFirstMoment_le`: `|E[g(Y)·Zᵢ]| ≤ I(P_t g(x))` for each coordinate `i`.
* `abs_firstMomentInDirection_le_sharp`: `|E[g(Y)·⟨a,Z⟩]| ≤ √n · I(P_t g(x))` for a unit
  vector `a`.
* `sum_sq_nDimFirstMoment_le`: `∑ᵢ E[g(Y)·Zᵢ]² ≤ n · I(P_t g(x))²`.
-/

open Finset

namespace Gaussian.RobustBorell

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open Classical BobkovHelpers

noncomputable section

namespace HalfspaceFirstMoment

/-- The noise standard deviation σ = √(1 - e^{-2t}). -/
abbrev ou_sigma := ouSigma

/-- `ρ = e^{-t}` is positive for all `t`. -/
lemma ou_rho_pos (t : ℝ) : 0 < ou_rho t := ouRho_pos t

/-- σ² = 1 - e^{-2t}. -/
lemma ou_sigma_sq (t : ℝ) (ht : 0 < t) : ou_sigma t ^ 2 = 1 - Real.exp (-2 * t) := by
  rw [ouSigma_sq_of_nonneg (le_of_lt ht), ouRho_sq]

/-- σ > 0 for t > 0. -/
lemma ou_sigma_pos (t : ℝ) (ht : 0 < t) : 0 < ou_sigma t := ouSigma_pos ht

/-- `σ ≤ 1` for all `t`, since `1 - e^{-2t} ≤ 1`. -/
lemma ou_sigma_le_one (t : ℝ) : ou_sigma t ≤ 1 := by
  unfold ou_sigma ouSigma
  rw [Real.sqrt_le_one]
  linarith [Real.exp_pos (-2 * t)]

/-- `ρ² + σ² = 1` for `t > 0`. -/
lemma ou_rho_sigma_identity (t : ℝ) (ht : 0 < t) :
    ou_rho t ^ 2 + ou_sigma t ^ 2 = 1 :=
  ouRho_sq_add_ouSigma_sq t (le_of_lt ht)

/-! ### The identity `ρ/σ = k_t` -/

/-- `e^{-t}/√(1-e^{-2t}) = 1/√(e^{2t}-1) = k_t(t)` for `t > 0`: the ratio `ρ/σ` is the
coefficient `k_t` of Mossel–Neeman. -/
lemma ou_rho_div_sigma_eq_k_t (t : ℝ) (ht : 0 < t) :
    ou_rho t / ou_sigma t = k_t t := by
  unfold ou_rho ou_sigma ouRho ouSigma k_t k_t'
  simp only [not_le.mpr ht, ↓reduceIte]
  have h_neg_eq : -2 * t = -(2 * t) := by ring
  conv_lhs => rw [h_neg_eq]
  -- Both sides equal 1/√(e^{2t} - 1)
  have hexp_pos : 0 < Real.exp (2 * t) - 1 := by
    have h1 : 1 < Real.exp (2 * t) := by rw [Real.one_lt_exp_iff]; linarith
    linarith
  have h1me_pos : 0 < 1 - Real.exp (-(2 * t)) := by
    have h1 : Real.exp (-(2 * t)) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  have hsigma_pos : 0 < Real.sqrt (1 - Real.exp (-(2 * t))) := Real.sqrt_pos.mpr h1me_pos
  -- Both sides are positive and their squares agree:
  -- (e^{-t} / √(1-e^{-2t}))² = e^{-2t} / (1-e^{-2t})
  -- (1 / √(e^{2t}-1))² = 1 / (e^{2t}-1)
  -- These are equal: e^{-2t} / (1-e^{-2t}) = 1 / (e^{2t}-1)
  -- because (1-e^{-2t}) * e^{2t} = e^{2t} - 1
  have h_key : (1 - Real.exp (-(2 * t))) * Real.exp (2 * t) = Real.exp (2 * t) - 1 := by
    rw [Real.exp_neg (2 * t)]
    field_simp
  have hlhs_pos : 0 < Real.exp (-t) / Real.sqrt (1 - Real.exp (-(2 * t))) :=
    div_pos (Real.exp_pos _) hsigma_pos
  have hrhs_pos : 0 < 1 / Real.sqrt (Real.exp (2 * t) - 1) :=
    div_pos one_pos (Real.sqrt_pos.mpr hexp_pos)
  rw [← Real.sqrt_sq hlhs_pos.le, ← Real.sqrt_sq hrhs_pos.le]
  congr 1
  rw [div_pow, div_pow, Real.sq_sqrt (le_of_lt h1me_pos), Real.sq_sqrt (le_of_lt hexp_pos)]
  rw [one_pow]
  rw [Real.exp_neg, inv_pow]
  have h_exp2 : Real.exp t ^ 2 = Real.exp (2 * t) := by rw [← Real.exp_nat_mul]; ring_nf
  rw [h_exp2]
  rw [div_eq_div_iff (ne_of_gt h1me_pos) (ne_of_gt hexp_pos)]
  rw [one_mul]
  rw [Real.exp_neg (2 * t)]
  field_simp

/-! ### Resampling identity for product Gaussians

Replacing one coordinate of a product Gaussian with an independent
Gaussian gives back the same distribution. This is the basis for the tower property. -/

/-- The update map φ(z, t) = update z i t is measurable. -/
lemma measurable_update_prod (i : Fin n) :
    Measurable (fun p : (Fin n → ℝ) × ℝ => Function.update p.1 i p.2) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self]; exact measurable_snd
  · simp only [Function.update_of_ne hj]; exact (measurable_pi_apply j).comp measurable_fst

/-- The pushforward of `γⁿ × γ¹` under `(z, s) ↦ update z i s` is `γⁿ`: every coordinate of
`update z i s` is an independent standard Gaussian (`z_j` for `j ≠ i`, and `s` for `j = i`). -/
lemma gaussianPi_prod_map_update (i : Fin n) :
    ((gaussianPi n).prod (gaussianReal 0 1)).map (fun p => Function.update p.1 i p.2) =
    gaussianPi n := by
  unfold gaussianPi
  symm
  apply MeasureTheory.Measure.pi_eq
  intro s hs
  rw [MeasureTheory.Measure.map_apply (measurable_update_prod i)
      (MeasurableSet.pi Set.countable_univ (fun j _ => hs j))]
  -- The preimage of π(univ, s) under update is {(z, t) : ∀ j ≠ i, z_j ∈ s_j, and t ∈ s_i}
  have h_preimage : (fun p : (Fin n → ℝ) × ℝ => Function.update p.1 i p.2) ⁻¹'
      Set.pi Set.univ s = (Set.pi Set.univ (Function.update s i Set.univ)) ×ˢ (s i) := by
    ext ⟨z, t⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
      Function.update_apply]
    constructor
    · intro h
      constructor
      · intro j
        by_cases hj : j = i
        · simp [hj]
        · simp only [hj, ↓reduceIte]
          have := h j
          simp only [hj, ↓reduceIte] at this
          exact this
      · have := h i
        simp only [↓reduceIte] at this
        exact this
    · intro ⟨hz, ht⟩ j
      by_cases hj : j = i
      · subst hj; simp only [↓reduceIte]; exact ht
      · simp only [hj, ↓reduceIte]
        have := hz j
        simp only [hj, ↓reduceIte] at this
        exact this
  rw [h_preimage, MeasureTheory.Measure.prod_prod]
  change (Measure.pi (fun _ : Fin n => gaussianReal 0 1))
      (Set.univ.pi (Function.update s i Set.univ)) * (gaussianReal 0 1) (s i) =
    ∏ i, (gaussianReal 0 1) (s i)
  rw [MeasureTheory.Measure.pi_pi]
  have h_update_prod : (∏ j : Fin n, (gaussianReal 0 1) (Function.update s i Set.univ j)) =
      (gaussianReal 0 1) Set.univ * ∏ j ∈ Finset.univ.erase i, (gaussianReal 0 1) (s j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp only [Function.update_self]
    · apply Finset.prod_congr rfl
      intro j hj
      simp only [Finset.mem_erase, ne_eq] at hj
      simp only [Function.update_of_ne hj.1]
  rw [h_update_prod]
  simp only [MeasureTheory.measure_univ, one_mul]
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]

/-- `gaussianPi n` is s-finite, as needed for Fubini. -/
instance gaussianPi_sfinite : SFinite (gaussianPi n) := by
  unfold gaussianPi
  infer_instance

/-- Resampling identity: for integrable measurable `f` on `γⁿ`,
`∫ f(z) dγⁿ(z) = ∫∫ f(update z₀ i s) dγ(s) dγⁿ(z₀)`.
It follows from `gaussianPi_prod_map_update` and Fubini. -/
lemma gaussianPi_resampling {f : (Fin n → ℝ) → ℝ} (hf : Measurable f)
    (hf_int : Integrable f (gaussianPi n)) (i : Fin n) :
    ∫ z, f z ∂(gaussianPi n) =
    ∫ z₀, ∫ s, f (Function.update z₀ i s) ∂(gaussianReal 0 1) ∂(gaussianPi n) := by
  -- Change of variables along `(z, s) ↦ update z i s`
  conv_lhs => rw [← gaussianPi_prod_map_update i]
  rw [MeasureTheory.integral_map (measurable_update_prod i).aemeasurable
      hf.aestronglyMeasurable]
  -- Fubini
  have h_mp : MeasurePreserving (fun p : (Fin n → ℝ) × ℝ => Function.update p.1 i p.2)
      ((gaussianPi n).prod (gaussianReal 0 1)) (gaussianPi n) :=
    ⟨measurable_update_prod i, gaussianPi_prod_map_update i⟩
  have h_int : Integrable (fun p : (Fin n → ℝ) × ℝ => f (Function.update p.1 i p.2))
      ((gaussianPi n).prod (gaussianReal 0 1)) :=
    h_mp.integrable_comp hf.aestronglyMeasurable |>.mpr hf_int
  exact MeasureTheory.integral_prod _ h_int

/-- The Ornstein–Uhlenbeck coupling `Y(z) = ρx + σz`, with `ρ = e^{-t}`, `σ = √(1-e^{-2t})`. -/
def ou_coupling (t : ℝ) (x : Fin n → ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  fun j => ou_rho t * x j + ou_sigma t * z j

/-! ### Conditioning on all coordinates but one -/

/-- The conditional function `h_{z₀}(s) = g(Y(update z₀ i s))`: `g(Y)` as a function of the
`i`-th coordinate `s` of `Z`, the other coordinates being fixed to those of `z₀`. -/
def conditionalFunction (g : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ)
    (i : Fin n) (z₀ : Fin n → ℝ) (s : ℝ) : ℝ :=
  g (ou_coupling t x (Function.update z₀ i s))

/-- The conditional function is measurable when `g` is. -/
lemma measurable_conditionalFunction (g : (Fin n → ℝ) → ℝ) (hg : Measurable g)
    (t : ℝ) (x : Fin n → ℝ) (i : Fin n) (z₀ : Fin n → ℝ) :
    Measurable (conditionalFunction g t x i z₀) := by
  unfold conditionalFunction ou_coupling
  apply hg.comp
  apply Measurable.add measurable_const
  apply Measurable.mul measurable_const
  exact measurable_update z₀ (a := i)

/-- The conditional function is `[0,1]`-valued if `g` is. -/
lemma conditionalFunction_mem_Icc (g : (Fin n → ℝ) → ℝ) (hg : ∀ y, g y ∈ Set.Icc 0 1)
    (t : ℝ) (x : Fin n → ℝ) (i : Fin n) (z₀ : Fin n → ℝ) (s : ℝ) :
    conditionalFunction g t x i z₀ s ∈ Set.Icc 0 1 :=
  hg _

/-- The conditional function is integrable against the 1D Gaussian. -/
lemma integrable_conditionalFunction (g : (Fin n → ℝ) → ℝ) (hg_meas : Measurable g)
    (hg_bound : ∀ y, g y ∈ Set.Icc 0 1) (t : ℝ) (x : Fin n → ℝ) (i : Fin n) (z₀ : Fin n → ℝ) :
    Integrable (conditionalFunction g t x i z₀) (gaussianReal 0 1) := by
  apply Integrable.of_bound
    (measurable_conditionalFunction g hg_meas t x i z₀).aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro s
  exact norm_le_one_of_mem_Icc_zero_one (conditionalFunction_mem_Icc g hg_bound t x i z₀ s)

/-! ### The 1D first moment of the conditional function -/

/-- The one-dimensional first moment of the conditional function, `∫ s · h_{z₀}(s) dγ(s)`. -/
def conditionalFirstMoment (g : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ)
    (i : Fin n) (z₀ : Fin n → ℝ) : ℝ :=
  ∫ s, s * conditionalFunction g t x i z₀ s ∂(gaussianReal 0 1)

/-- The conditional mean `∫ h_{z₀}(s) dγ(s)` of `g(Y)` given the coordinates of `Z` other than
`i`. It depends only on the coordinates of `z₀` other than `i`. -/
def conditionalMean (g : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ)
    (i : Fin n) (z₀ : Fin n → ℝ) : ℝ :=
  ∫ s, conditionalFunction g t x i z₀ s ∂(gaussianReal 0 1)

/-- The conditional mean is in `[0,1]` if `g` is `[0,1]`-valued. -/
lemma conditionalMean_mem_Icc (g : (Fin n → ℝ) → ℝ) (hg_meas : Measurable g)
    (hg_bound : ∀ y, g y ∈ Set.Icc 0 1) (t : ℝ) (x : Fin n → ℝ) (i : Fin n) (z₀ : Fin n → ℝ) :
    conditionalMean g t x i z₀ ∈ Set.Icc 0 1 := by
  unfold conditionalMean
  constructor
  · apply integral_nonneg
    intro s
    exact (conditionalFunction_mem_Icc g hg_bound t x i z₀ s).1
  · calc ∫ s, conditionalFunction g t x i z₀ s ∂gaussianReal 0 1
        ≤ ∫ s, (1 : ℝ) ∂gaussianReal 0 1 := by
          apply integral_mono (integrable_conditionalFunction g hg_meas hg_bound t x i z₀)
            (integrable_const 1)
          intro s
          exact (conditionalFunction_mem_Icc g hg_bound t x i z₀ s).2
      _ = 1 := by rw [integral_const]; simp

/-- The conditional mean is measurable in `z₀`. -/
lemma measurable_conditionalMean (g : (Fin n → ℝ) → ℝ) (hg_meas : Measurable g)
    (t : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    Measurable (fun z₀ => conditionalMean g t x i z₀) := by
  unfold conditionalMean conditionalFunction ou_coupling
  -- `StronglyMeasurable.integral_prod_right'`: integrating a strongly measurable function
  -- over one coordinate preserves strong measurability.
  -- The integrand (z₀, s) ↦ g(ρx + σ(update z₀ i s)) is measurable as a composition
  have h_meas_uncurry : Measurable (fun p : (Fin n → ℝ) × ℝ =>
      g (fun j => ou_rho t * x j + ou_sigma t * Function.update p.1 i p.2 j)) := by
    apply hg_meas.comp
    apply Measurable.of_eval
    intro j
    apply Measurable.add
    · exact measurable_const
    · apply Measurable.mul (f := fun _ => ou_sigma t)
        (g := fun p : (Fin n → ℝ) × ℝ => Function.update p.1 i p.2 j) measurable_const
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self]
        exact measurable_snd
      · simp only [Function.update_of_ne hj]
        exact (measurable_pi_apply j).comp measurable_fst
  have h_sm : StronglyMeasurable (fun p : (Fin n → ℝ) × ℝ =>
      g (fun j => ou_rho t * x j + ou_sigma t * Function.update p.1 i p.2 j)) :=
    h_meas_uncurry.stronglyMeasurable
  exact h_sm.integral_prod_right'.measurable

/-- Tower property: the average over `z₀ ∼ γⁿ` of the conditional means is `P_t g(x)`,
`E_{z₀}[E[g(Y) | Z_{-i} = z₀_{-i}]] = E[g(Y)] = P_t g(x)`. The proof applies
`gaussianPi_resampling` to `f(z) = g(ρx + σz)`. -/
lemma avg_conditionalMean_eq_ou (g : (Fin n → ℝ) → ℝ) (hg_meas : Measurable g)
    (hg_bound : ∀ y, g y ∈ Set.Icc 0 1) (t : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    ∫ z₀, conditionalMean g t x i z₀ ∂(gaussianPi n) = ornsteinUhlenbeck' n t g x := by
  unfold ornsteinUhlenbeck' conditionalMean conditionalFunction
  let f : (Fin n → ℝ) → ℝ := fun z => g (ou_coupling t x z)
  have h_ou_meas : Measurable (ou_coupling t x) := by
    unfold ou_coupling
    apply Measurable.of_eval
    intro j
    apply Measurable.add
    · exact measurable_const
    · exact Measurable.mul measurable_const (measurable_pi_apply j)
  have hf_meas : Measurable f := hg_meas.comp h_ou_meas
  -- bounded functions are integrable on probability measures
  have : IsProbabilityMeasure (gaussianPi n) := by unfold gaussianPi; infer_instance
  have hf_int : Integrable f (gaussianPi n) := by
    apply Integrable.of_bound hf_meas.aestronglyMeasurable 1
    apply Filter.Eventually.of_forall
    intro z
    exact norm_le_one_of_mem_Icc_zero_one (hg_bound (ou_coupling t x z))
  have h_resample := gaussianPi_resampling hf_meas hf_int i
  -- Identify the noise operator with `ou_coupling`: `√(1 - e^{-2t}) = σ`
  have h_sigma_eq : Real.sqrt (1 - Real.exp (-t) ^ 2) = ou_sigma t := by
    unfold ou_sigma
    congr 1
    rw [sq, ← Real.exp_add]
    ring_nf
  simp only [gaussianNoiseOp, h_sigma_eq]
  convert h_resample.symm using 2
  funext z
  congr 1

/-- The one-dimensional first-moment bound applied to the conditional function:
`|∫ s · h_{z₀}(s) dγ(s)| ≤ I(∫ h_{z₀}(s) dγ(s))`, i.e. the conditional first moment is at most
`I` of the conditional mean. -/
lemma abs_conditionalFirstMoment_le_conditionalMean (g : (Fin n → ℝ) → ℝ) (hg_meas : Measurable g)
    (hg_bound : ∀ y, g y ∈ Set.Icc 0 1) (t : ℝ) (x : Fin n → ℝ) (i : Fin n) (z₀ : Fin n → ℝ) :
    |conditionalFirstMoment g t x i z₀| ≤
    gaussianIsoProfile (conditionalMean g t x i z₀) := by
  unfold conditionalFirstMoment conditionalMean
  have h_comm : ∀ s, s * conditionalFunction g t x i z₀ s =
      conditionalFunction g t x i z₀ s * s := fun s => mul_comm _ _
  simp_rw [h_comm]
  exact abs_integral_mul_id_le_gaussianIsoProfile_of_mem_Icc
    (conditionalFunction g t x i z₀)
    (measurable_conditionalFunction g hg_meas t x i z₀)
    (conditionalFunction_mem_Icc g hg_bound t x i z₀)
    (integrable_conditionalFunction g hg_meas hg_bound t x i z₀)

/-! ### The n-dimensional first moment via Fubini -/

/-- The `i`-th first moment `E[g(Y) · Zᵢ]` of `g` under the Ornstein–Uhlenbeck coupling. -/
def nDimFirstMoment (g : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∫ z, (z i) * g (ou_coupling t x z) ∂(gaussianPi n)

/-- The `i`-th first moment is the average of the conditional first moments:
`E[g(Y) · Zᵢ] = E_{z₀}[∫ s · h_{z₀}(s) dγ(s)]`. The proof applies `gaussianPi_resampling` to
`f(z) = zᵢ · g(ρx + σz)` and uses `(update z₀ i s) i = s`. -/
lemma nDimFirstMoment_eq_avg_conditionalFirstMoment (g : (Fin n → ℝ) → ℝ)
    (hg_meas : Measurable g) (hg_bound : ∀ y, g y ∈ Set.Icc 0 1)
    (t : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    nDimFirstMoment g t x i =
    ∫ z₀, conditionalFirstMoment g t x i z₀ ∂(gaussianPi n) := by
  unfold nDimFirstMoment conditionalFirstMoment conditionalFunction
  let f : (Fin n → ℝ) → ℝ := fun z => z i * g (ou_coupling t x z)
  have h_ou_meas : Measurable (ou_coupling t x) := by
    unfold ou_coupling
    apply Measurable.of_eval
    intro j
    apply Measurable.add
    · exact measurable_const
    · exact Measurable.mul measurable_const (measurable_pi_apply j)
  have hf_meas : Measurable f := (measurable_pi_apply i).mul (hg_meas.comp h_ou_meas)
  have : IsProbabilityMeasure (gaussianPi n) := by unfold gaussianPi; infer_instance
  -- `zᵢ` is integrable and `g` is bounded
  have hf_int : Integrable f (gaussianPi n) := by
    unfold f
    -- z_i is integrable via measure preservation from 1D Gaussian
    have h_mp_i : MeasurePreserving (Function.eval i) (gaussianPi n) (gaussianReal 0 1) := by
      unfold gaussianPi
      exact MeasureTheory.measurePreserving_eval (μ := fun _ => gaussianReal 0 1) i
    have h_zi_int : Integrable (fun z : Fin n → ℝ => z i) (gaussianPi n) := by
      have h1 := ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) (1 : NNReal)
      have h1_int : Integrable id (gaussianReal 0 1) := h1.integrable le_rfl
      exact (h_mp_i.integrable_comp measurable_id.aestronglyMeasurable).mpr h1_int
    -- g ∘ ou_coupling is bounded by 1
    have h_g_bdd : ∀ᵐ z ∂(gaussianPi n), ‖g (ou_coupling t x z)‖ ≤ 1 := by
      filter_upwards with z
      exact norm_le_one_of_mem_Icc_zero_one (hg_bound (ou_coupling t x z))
    exact h_zi_int.mul_bdd (hg_meas.comp h_ou_meas).aestronglyMeasurable h_g_bdd
  have h_resample := gaussianPi_resampling hf_meas hf_int i
  have h_update_i : ∀ (z₀ : Fin n → ℝ) (s : ℝ), (Function.update z₀ i s) i = s :=
    fun z₀ s => Function.update_self i s z₀
  rw [h_resample]
  congr 1
  ext z₀
  congr 1
  ext s
  show (Function.update z₀ i s) i * g (ou_coupling t x (Function.update z₀ i s)) =
       s * g (ou_coupling t x (Function.update z₀ i s))
  rw [h_update_i]

/-- The product Gaussian is a finite measure. -/
instance : IsFiniteMeasure (gaussianPi n) := by
  unfold gaussianPi
  infer_instance

/-- The product Gaussian is a probability measure. -/
instance : IsProbabilityMeasure (gaussianPi n) := by
  unfold gaussianPi
  infer_instance

/-- `|E[g(Y) · Zᵢ]| ≤ I(P_t g(x))` for measurable `[0,1]`-valued `g`.

Proof outline:
1. Fubini: the first moment is the average of the conditional first moments.
2. Triangle inequality: `|E[·]| ≤ E[|·|]`.
3. The one-dimensional bound: each conditional first moment is at most `I` of the conditional
   mean.
4. Jensen for the concave `I`: `E[I(conditional mean)] ≤ I(E[conditional mean])`.
5. Tower property: `E[conditional mean] = P_t g(x)`. -/
lemma abs_nDimFirstMoment_le (g : (Fin n → ℝ) → ℝ) (hg_meas : Measurable g)
    (hg_bound : ∀ y, g y ∈ Set.Icc 0 1) (t : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    |nDimFirstMoment g t x i| ≤ gaussianIsoProfile (ornsteinUhlenbeck' n t g x) := by
  -- Fubini
  rw [nDimFirstMoment_eq_avg_conditionalFirstMoment g hg_meas hg_bound t x i]
  have h_mem : ∀ z₀, conditionalMean g t x i z₀ ∈ Set.Icc (0:ℝ) 1 :=
    conditionalMean_mem_Icc g hg_meas hg_bound t x i
  have h_cond_integrable : Integrable (fun z₀ => conditionalMean g t x i z₀) (gaussianPi n) := by
    apply Integrable.of_bound (C := 1)
    · exact (measurable_conditionalMean g hg_meas t x i).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun z₀ =>
        (Real.norm_of_nonneg (h_mem z₀).1).symm ▸ (h_mem z₀).2
  -- `I(conditional mean)` is integrable since `0 ≤ I ≤ 1`
  have h_I_integrable : Integrable (fun z₀ => gaussianIsoProfile (conditionalMean g t x i z₀))
      (gaussianPi n) := by
    apply Integrable.of_bound (C := 1)
    · exact (gaussianIsoProfile_measurable.comp
        (measurable_conditionalMean g hg_meas t x i)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun z₀ => by
        rw [Real.norm_eq_abs]
        exact gaussianIsoProfile_abs_le_one'
  calc |∫ z₀, conditionalFirstMoment g t x i z₀ ∂gaussianPi n|
      -- triangle inequality
      ≤ ∫ z₀, |conditionalFirstMoment g t x i z₀| ∂gaussianPi n :=
          abs_integral_le_integral_abs
      -- one-dimensional bound on each conditional first moment
    _ ≤ ∫ z₀, gaussianIsoProfile (conditionalMean g t x i z₀) ∂gaussianPi n := by
          apply integral_mono_of_nonneg
          · exact Filter.Eventually.of_forall (fun _ => abs_nonneg _)
          · exact h_I_integrable
          · exact Filter.Eventually.of_forall
              (fun z₀ => abs_conditionalFirstMoment_le_conditionalMean g hg_meas hg_bound t x i z₀)
      -- Jensen for the concave `I`, then the tower property
    _ ≤ gaussianIsoProfile (ornsteinUhlenbeck' n t g x) := by
          rw [← avg_conditionalMean_eq_ou g hg_meas hg_bound t x i]
          apply ConcaveOn.le_map_integral gaussianIsoProfile_concaveOn
          · exact gaussianIsoProfile_continuousOn
          · exact isClosed_Icc
          · exact Filter.Eventually.of_forall h_mem
          · exact h_cond_integrable
          · exact h_I_integrable

/-! ### First moments in a direction

For a unit vector `a`, `firstMomentInDirection g t x a = ∑ᵢ aᵢ E[g(Y)·Zᵢ] = E[g(Y)·⟨a,Z⟩]`.
The bound proved here, `abs_firstMomentInDirection_le_sharp`, combines the coordinatewise bounds
with `|a|₁ ≤ √n`, and gives `∑ᵢ E[g(Y)·Zᵢ]² ≤ n · I(P_t g(x))²`. The dimension-free bound
`∑ᵢ E[g(Y)·Zᵢ]² ≤ I(P_t g(x))²`, obtained by applying the one-dimensional bound to
`⟨a, Z⟩ ∼ N(0,1)` directly, is `sum_sq_nDimFirstMoment_le_gaussianIsoProfile` in
`Gaussian.RobustBorell.FirstMoment.Sharp`. -/

/-- The first moment in direction `a`, `∑ᵢ aᵢ E[g(Y)·Zᵢ]`. -/
def firstMomentInDirection (g : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ) (a : Fin n → ℝ) : ℝ :=
  ∑ i, a i * nDimFirstMoment g t x i

/-- The first moment in direction `a` equals `E[g(Y)·⟨a,Z⟩]`. -/
lemma firstMomentInDirection_eq_integral (g : (Fin n → ℝ) → ℝ) (hg_meas : Measurable g)
    (hg_bound : ∀ y, g y ∈ Set.Icc 0 1) (t : ℝ) (x : Fin n → ℝ) (a : Fin n → ℝ) :
    firstMomentInDirection g t x a =
    ∫ z, (linearFunctional a z) * g (ou_coupling t x z) ∂(gaussianPi n) := by
  unfold firstMomentInDirection nDimFirstMoment linearFunctional
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  -- linearity of the integral
  conv_rhs =>
    rw [show (fun z => (∑ i, a i * z i) * g (ou_coupling t x z)) =
            (fun z => ∑ i, a i * (z i * g (ou_coupling t x z))) by
              ext z; rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro i _; ring]
  symm
  rw [integral_finsetSum Finset.univ]
  · congr 1
    ext i
    simpa [mul_assoc] using
      (MeasureTheory.integral_const_mul (μ := gaussianPi n) (r := a i)
        (fun z : Fin n → ℝ => z i * g (ou_coupling t x z)))
  · intro i _
    -- Integrability of zᵢ * g(Y)
    have h_ou_meas : Measurable (ou_coupling t x) := by
      unfold ou_coupling
      apply Measurable.of_eval
      intro j
      exact (measurable_const.add (measurable_const.mul (measurable_pi_apply j)))
    have h_mp_i : MeasurePreserving (Function.eval i) (gaussianPi n) (gaussianReal 0 1) := by
      unfold gaussianPi
      exact MeasureTheory.measurePreserving_eval (μ := fun _ => gaussianReal 0 1) i
    have h_zi : Integrable (fun z : Fin n → ℝ => z i) (gaussianPi n) := by
      have h1 := ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) (1 : NNReal)
      have h1_int : Integrable id (gaussianReal 0 1) := h1.integrable le_rfl
      exact (h_mp_i.integrable_comp measurable_id.aestronglyMeasurable).mpr h1_int
    have h_zi_g : Integrable (fun z => z i * g (ou_coupling t x z)) (gaussianPi n) := by
      apply Integrable.mul_bdd h_zi (hg_meas.comp h_ou_meas).aestronglyMeasurable (c := 1)
      filter_upwards with z
      exact norm_le_one_of_mem_Icc_zero_one (hg_bound (ou_coupling t x z))
    exact h_zi_g.const_mul (a i)

/-! ### Orthogonal decomposition and one-dimensional lemmas -/

/-- Orthogonal decomposition `z = ⟨a,z⟩·a + (z - ⟨a,z⟩·a)`. -/
lemma orthogonal_decomposition (a z : Fin n → ℝ) :
    z = (∑ i, a i * z i) • (fun i => a i) + (fun i => z i - (∑ j, a j * z j) * a i) := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- For a unit vector `a`, the component `z - ⟨a,z⟩·a` is orthogonal to `a`. -/
lemma orthogonal_component_perp (a z : Fin n → ℝ) (ha_unit : ∑ i, (a i)^2 = 1) :
    ∑ i, a i * (z i - (∑ j, a j * z j) * a i) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  have h : ∑ i, a i * ((∑ j, a j * z j) * a i) = (∑ j, a j * z j) * ∑ i, (a i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h, ha_unit, mul_one, sub_self]

/-- The one-dimensional first-moment bound `|∫ s · h(s) dγ(s)| ≤ I(∫ h dγ)` for measurable
`h` with values in `[0,1]`. -/
lemma abs_integral_id_mul_le_gaussianIsoProfile (h : ℝ → ℝ) (hh_meas : Measurable h)
    (hh_bound : ∀ s, h s ∈ Set.Icc 0 1) :
    |∫ s, s * h s ∂(gaussianReal 0 1)| ≤
    gaussianIsoProfile (∫ s, h s ∂(gaussianReal 0 1)) := by
  have h_comm : ∀ s, s * h s = h s * s := fun s => mul_comm _ _
  simp_rw [h_comm]
  have hh_int : Integrable h (gaussianReal 0 1) := by
    apply Integrable.of_bound (C := 1) hh_meas.aestronglyMeasurable
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hh_bound s).1], (hh_bound s).2⟩
  exact abs_integral_mul_id_le_gaussianIsoProfile_of_mem_Icc h hh_meas hh_bound hh_int

/-- Jensen's inequality for the concave Gaussian isoperimetric profile: `E[I(h)] ≤ I(E[h])` for
integrable measurable `h` with values in `[0,1]`. -/
lemma gaussianIsoProfile_jensen_integral (h : ℝ → ℝ) (hh_meas : Measurable h)
    (hh_bound : ∀ s, h s ∈ Set.Icc 0 1)
    (hh_integrable : Integrable h (gaussianReal 0 1)) :
    ∫ s, gaussianIsoProfile (h s) ∂(gaussianReal 0 1) ≤
    gaussianIsoProfile (∫ s, h s ∂(gaussianReal 0 1)) := by
  -- `I(h)` is integrable since `0 ≤ I ≤ 1`
  have hIh_int : Integrable (fun s => gaussianIsoProfile (h s)) (gaussianReal 0 1) := by
    apply Integrable.of_bound (C := 1)
    · exact (gaussianIsoProfile_measurable.comp hh_meas).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs]
        exact gaussianIsoProfile_abs_le_one'
  apply ConcaveOn.le_map_integral gaussianIsoProfile_concaveOn
  · exact gaussianIsoProfile_continuousOn
  · exact isClosed_Icc
  · exact Filter.Eventually.of_forall hh_bound
  · exact hh_integrable
  · exact hIh_int

/-! ### Dimension-dependent bounds -/

/-- For a unit vector `a`, `|E[g(Y)·⟨a,Z⟩]| ≤ √n · I(P_t g(x))`. The proof combines the
coordinatewise bounds `abs_nDimFirstMoment_le` with the triangle inequality and
`|a|₁ ≤ √n |a|₂`; the factor `√n` is not sharp. -/
theorem abs_firstMomentInDirection_le_sharp (g : (Fin n → ℝ) → ℝ) (hg_meas : Measurable g)
    (hg_bound : ∀ y, g y ∈ Set.Icc 0 1) (t : ℝ) (x : Fin n → ℝ)
    (a : Fin n → ℝ) (ha_unit : ∑ i, (a i)^2 = 1) :
    |firstMomentInDirection g t x a| ≤
    Real.sqrt n * gaussianIsoProfile (ornsteinUhlenbeck' n t g x) := by
  unfold firstMomentInDirection
  calc |∑ i, a i * nDimFirstMoment g t x i|
      ≤ ∑ i, |a i * nDimFirstMoment g t x i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |a i| * |nDimFirstMoment g t x i| := by
        congr 1; ext i; rw [abs_mul]
    _ ≤ ∑ i, |a i| * gaussianIsoProfile (ornsteinUhlenbeck' n t g x) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left (abs_nDimFirstMoment_le g hg_meas hg_bound t x i)
        exact abs_nonneg _
    _ = (∑ i, |a i|) * gaussianIsoProfile (ornsteinUhlenbeck' n t g x) := by
        rw [Finset.sum_mul]
    _ ≤ Real.sqrt n * gaussianIsoProfile (ornsteinUhlenbeck' n t g x) := by
        apply mul_le_mul_of_nonneg_right _ (gaussianIsoProfile_nonneg _)
        -- `|a|₁ ≤ √n · |a|₂ = √n` by Cauchy–Schwarz with the all-ones vector
        have h_cs : ∑ i, |a i| ≤ Real.sqrt n * Real.sqrt (∑ i, (a i)^2) := by
          have h_csq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun _ : Fin n => (1 : ℝ)) (fun i => |a i|)
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h_csq
          simp only [mul_one] at h_csq
          have h_sq_abs : ∑ i : Fin n, |a i|^2 = ∑ i, (a i)^2 := by
            apply Finset.sum_congr rfl; intro i _; rw [sq_abs]
          rw [h_sq_abs] at h_csq
          have h_sum_nn : 0 ≤ ∑ i : Fin n, |a i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
          have h_prod_nn : 0 ≤ Real.sqrt n * Real.sqrt (∑ i, (a i)^2) :=
            mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          rw [← Real.sqrt_sq h_sum_nn, ← Real.sqrt_sq h_prod_nn]
          apply Real.sqrt_le_sqrt
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
              Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
          exact h_csq
        rw [ha_unit, Real.sqrt_one, mul_one] at h_cs
        exact h_cs

/-- `∑ᵢ E[g(Y)·Zᵢ]² ≤ n · I(P_t g(x))²`. For a nonzero moment vector `v`, apply
`abs_firstMomentInDirection_le_sharp` to `a = v/|v|` and square; the zero vector is trivial. -/
theorem sum_sq_nDimFirstMoment_le (g : (Fin n → ℝ) → ℝ) (hg_meas : Measurable g)
    (hg_bound : ∀ y, g y ∈ Set.Icc 0 1) (t : ℝ) (x : Fin n → ℝ) :
    ∑ i, (nDimFirstMoment g t x i)^2 ≤ n * (gaussianIsoProfile (ornsteinUhlenbeck' n t g x))^2 := by
  let v : Fin n → ℝ := fun i => nDimFirstMoment g t x i
  let v_norm_sq := ∑ i, (v i)^2
  by_cases hv : v_norm_sq = 0
  · simp only [v, v_norm_sq] at hv
    rw [hv]
    have : 0 ≤ n * (gaussianIsoProfile (ornsteinUhlenbeck' n t g x)) ^ 2 :=
      mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
    simpa using this
  · have hv_pos : 0 < v_norm_sq := by
      apply lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => sq_nonneg (v i)))
      exact Ne.symm hv
    -- the unit vector a = v / |v|
    let v_norm := Real.sqrt v_norm_sq
    have hv_norm_pos : 0 < v_norm := Real.sqrt_pos.mpr hv_pos
    have hv_norm_ne : v_norm ≠ 0 := ne_of_gt hv_norm_pos
    let a : Fin n → ℝ := fun i => v i / v_norm
    have ha_unit : ∑ i, (a i)^2 = 1 := by
      simp only [a, div_pow]
      rw [← Finset.sum_div]
      have : v_norm^2 = v_norm_sq := Real.sq_sqrt (le_of_lt hv_pos)
      rw [this]
      exact div_self hv
    have h_inner : ∑ i, a i * v i = v_norm := by
      simp only [a]
      have h1 : ∑ i, v i / v_norm * v i = (∑ i, (v i)^2) / v_norm := by
        have h_eq : ∀ i, v i / v_norm * v i = (v i)^2 / v_norm := by
          intro i
          rw [div_mul_eq_mul_div, mul_comm (v i) (v i), ← sq]
        simp_rw [h_eq]
        rw [Finset.sum_div]
      rw [h1]
      have h_sum_nn : 0 ≤ ∑ i : Fin n, (v i) ^ 2 :=
        Finset.sum_nonneg (fun i _ => sq_nonneg (v i))
      simp only [v_norm]
      rw [div_eq_iff (Real.sqrt_ne_zero'.mpr hv_pos)]
      rw [← Real.sqrt_mul h_sum_nn, Real.sqrt_mul_self h_sum_nn]
    -- ⟨a, v⟩ = |v|, so the direction bound gives |v| ≤ √n · I(P_t g(x))
    have h_sharp := abs_firstMomentInDirection_le_sharp g hg_meas hg_bound t x a ha_unit
    have h_eq : firstMomentInDirection g t x a = v_norm := by
      unfold firstMomentInDirection
      convert h_inner using 2
    rw [h_eq, abs_of_pos hv_norm_pos] at h_sharp
    -- square both sides
    have h_sq : v_norm^2 ≤ n * (gaussianIsoProfile (ornsteinUhlenbeck' n t g x))^2 := by
      have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hI_nn : 0 ≤ gaussianIsoProfile (ornsteinUhlenbeck' n t g x) :=
        gaussianIsoProfile_nonneg (ornsteinUhlenbeck' n t g x)
      have : v_norm ≤ Real.sqrt n * gaussianIsoProfile (ornsteinUhlenbeck' n t g x) := h_sharp
      have habs :
          |v_norm| ≤ |Real.sqrt n * gaussianIsoProfile (ornsteinUhlenbeck' n t g x)| := by
        have hv_nn : 0 ≤ v_norm := (le_of_lt hv_norm_pos)
        have hR_nn : 0 ≤ Real.sqrt n * gaussianIsoProfile (ornsteinUhlenbeck' n t g x) :=
          mul_nonneg (Real.sqrt_nonneg _) hI_nn
        simpa [abs_of_nonneg hv_nn, abs_of_nonneg hR_nn] using this
      have hsq : v_norm ^ 2 ≤ (Real.sqrt n * gaussianIsoProfile (ornsteinUhlenbeck' n t g x)) ^ 2 :=
        (sq_le_sq).2 habs
      simpa [mul_pow, Real.sq_sqrt hn_nn, mul_assoc, mul_left_comm, mul_comm] using hsq
    simp only [v_norm] at h_sq
    rw [Real.sq_sqrt (le_of_lt hv_pos)] at h_sq
    exact h_sq


end HalfspaceFirstMoment

end

end Gaussian.RobustBorell
