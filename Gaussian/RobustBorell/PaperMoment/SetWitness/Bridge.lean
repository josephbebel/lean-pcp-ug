import Gaussian.RobustBorell.PaperMoment.SetWitness.Quantities

/-!
# Comparison with the `K_min` witnesses

When `f` is close to an indicator of mean `1/2`, the quantities `δ'`, `Eclose` and `closeTR`
are bounded by their `K_min` versions; `symmDiff_bound_of_paperMomentSmallSWitnessMeanHalf` gives
the resulting symmetric-difference bound for a set of measure `1/2`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- If `g` is `[0,1]`-valued with mean `1/2` and `‖g - 1_A‖₁ ≤ η < 1/2`, then
`δ' = (Δ / K(t))^r` is at most its `K_min` version `section6_paperMomentDeltaPrimeKmin`. -/
lemma section6_deltaPrime_le_deltaPrimeKmin_of_indicator_close_meanHalf_sq
    {ρ r tLeft t η Δ : ℝ}
    {A : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hr0 : 0 < r) (hr1 : r < 1)
    (htLeft : 0 < tLeft) (ht : tLeft < t)
    (hβLeft : 6 * (r / (1 - r)) * (k_t tLeft) ^ 2 ≤ 1)
    (hA : MeasurableSet A)
    (hg_meas : Measurable g)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hg_mean : gaussianMean n g = (1 / 2 : ℝ))
    (hη_lt_half : η < (1 / 2 : ℝ))
    (hL1 :
      gaussianL1Distance' n g (gaussianIndicator (n := n) A) ≤ η)
    (hΔ_nonneg : 0 ≤ Δ) :
    (Δ / section6_K_paperMoment_simplified (n := n) ρ g t r) ^ r ≤
      section6_paperMomentDeltaPrimeKmin ρ r tLeft η Δ := by
  exact section6_deltaPrime_le_of_indicator_close_meanHalf_sq
    (n := n) (ρ := ρ) (r := r) (tLeft := tLeft) (t := t) (η := η)
    (Δ := Δ) (A := A) (g := g)
    hρ hr0 hr1 htLeft ht hβLeft hA hg_meas hg01 hg_mean hη_lt_half hL1 hΔ_nonneg

lemma section6_Eclose_le_EcloseKmin_of_indicator_close_meanHalf_sq
    {ρ r tLeft t η Δ : ℝ}
    {A : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hr0 : 0 < r) (hr1 : r < 1)
    (htLeft : 0 < tLeft) (ht : tLeft < t)
    (hβLeft : 6 * (r / (1 - r)) * (k_t tLeft) ^ 2 ≤ 1)
    (hA : MeasurableSet A)
    (hg_meas : Measurable g)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hg_mean : gaussianMean n g = (1 / 2 : ℝ))
    (hη_lt_half : η < (1 / 2 : ℝ))
    (hL1 :
      gaussianL1Distance' n g (gaussianIndicator (n := n) A) ≤ η)
    (hΔ_nonneg : 0 ≤ Δ) :
    section6_paperMomentEclose η ρ t r
        ((Δ / section6_K_paperMoment_simplified (n := n) ρ g t r) ^ r) ≤
      section6_paperMomentEcloseKmin η ρ tLeft t r Δ := by
  exact section6_paperMomentEclose_le_of_deltaPrime_le
    (section6_deltaPrime_le_deltaPrimeKmin_of_indicator_close_meanHalf_sq
      (n := n) (ρ := ρ) (r := r) (tLeft := tLeft) (t := t) (η := η) (Δ := Δ)
      (A := A) (g := g) hρ hr0 hr1
      (htLeft := htLeft) (ht := ht) (hβLeft := hβLeft) (hA := hA)
      (hg_meas := hg_meas) (hg01 := hg01) (hg_mean := hg_mean)
      (hη_lt_half := hη_lt_half) (hL1 := hL1) (hΔ_nonneg := hΔ_nonneg))

lemma section6_closeTR_le_closeTRKmin_of_indicator_close_meanHalf_sq
    {ρ r tLeft t η α Δ : ℝ}
    {A : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hr0 : 0 < r) (hr1 : r < 1)
    (htLeft : 0 < tLeft) (ht : tLeft < t)
    (hβLeft : 6 * (r / (1 - r)) * (k_t tLeft) ^ 2 ≤ 1)
    (hA : MeasurableSet A)
    (hg_meas : Measurable g)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hg_mean : gaussianMean n g = (1 / 2 : ℝ))
    (hη_lt_half : η < (1 / 2 : ℝ))
    (hL1 :
      gaussianL1Distance' n g (gaussianIndicator (n := n) A) ≤ η)
    (hΔ_nonneg : 0 ≤ Δ)
    (hα : 0 < α) :
    section6_paperMomentCloseTR η ρ t r
        ((Δ / section6_K_paperMoment_simplified (n := n) ρ g t r) ^ r) α ≤
      section6_paperMomentCloseTRKmin η ρ tLeft t r α Δ := by
  exact section6_paperMomentCloseTR_le_of_deltaPrime_le hα
    (section6_deltaPrime_le_deltaPrimeKmin_of_indicator_close_meanHalf_sq
      (n := n) (ρ := ρ) (r := r) (tLeft := tLeft) (t := t) (η := η) (Δ := Δ)
      (A := A) (g := g) hρ hr0 hr1
      (htLeft := htLeft) (ht := ht) (hβLeft := hβLeft) (hA := hA)
      (hg_meas := hg_meas) (hg01 := hg01) (hg_mean := hg_mean)
      (hη_lt_half := hη_lt_half) (hL1 := hL1) (hΔ_nonneg := hΔ_nonneg))

/-- Symmetric-difference bound in the small-`s` case, for a set `A` of Gaussian measure `1/2`
and a halfspace `B` of the same measure. If `‖P_t 1_A - P_{t+s} 1_B‖₂` is at most the `K_min`
closeness `section6_paperMomentCloseTRKmin η ρ t t₀ r α Δ` and
`E[1_A · P_t 1_A] ≥ E[1_B · P_t 1_B] - δ`, then `γ(A ∆ B) ≤ 8 max(w, (e^{2t} - 1)^{1/4} √w)`,
where `w = section6_paperMomentSmallSWitnessMeanHalf η ρ t t₀ r α Δ δ`. -/
lemma symmDiff_bound_of_paperMomentSmallSWitnessMeanHalf
    (t : ℝ) (ht : 0 < t)
    (A B : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hB : IsHalfspace B)
    (hAμ : gaussianMeasure' n A = (1 / 2 : ℝ))
    (s : ℝ) (hs : 0 < s)
    (η ρ t₀ r α Δ δ : ℝ)
    (hεclose_nonneg :
      0 ≤ section6_paperMomentCloseTRKmin η ρ t t₀ r α Δ)
    (hδ_nonneg : 0 ≤ δ)
    (hvol : gaussianMeasure' n A = gaussianMeasure' n B)
    (hparallel :
      ∃ (a : Fin n → ℝ) (b c : ℝ),
        B = {x | ∑ i : Fin n, a i * x i ≥ b} ∧
        B = {x | ∑ i : Fin n, a i * x i ≥ c})
    (hclose :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B)) ≤
          section6_paperMomentCloseTRKmin η ρ t t₀ r α Δ)
    (hcross :
      gaussianMean n (fun x => gaussianIndicator (n := n) A x *
        ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A) x) ≥
        gaussianMean n (fun x => gaussianIndicator (n := n) B x *
          ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B) x) - δ) :
    gaussianMeasure' n (symmDiff A B) ≤
      8 * max (section6_paperMomentSmallSWitnessMeanHalf η ρ t t₀ r α Δ δ)
        ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) *
          Real.sqrt (section6_paperMomentSmallSWitnessMeanHalf η ρ t t₀ r α Δ δ)) := by
  simpa [section6_paperMomentSmallSWitnessMeanHalf] using
    symmDiff_bound_of_smallSSetWitnessMeanHalf (n := n) (t := t) ht
      (A := A) (B := B) (hA := hA) (hB := hB) (hAμ := hAμ)
      (s := s) (hs := hs)
      (ε₁ := section6_paperMomentCloseTRKmin η ρ t t₀ r α Δ)
      (ε₂ := δ) hεclose_nonneg hδ_nonneg
      (hvol := hvol) (hparallel := hparallel) (hclose := hclose) (hcross := hcross)

end

end Gaussian.RobustBorell
