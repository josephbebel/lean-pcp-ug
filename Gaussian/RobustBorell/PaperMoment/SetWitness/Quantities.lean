import Gaussian.RobustBorell.PaperMoment.SetWitness.Lower
import Gaussian.RobustBorell.TimeReversal.SmallS.SetFinish

/-!
# Section 6 witnesses with the `K_min` lower bound

The error quantities `Eclose` and `closeTR` of Section 6 of Mossel–Neeman evaluated at
`δ' = (Δ / K_min)^r`, in coarse and paper versions, for mean `1/2` and for general mean, together
with the small-`s` and same-time witnesses used in the set theorem.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- `Eclose` at the deficit parameter `δ' = (Δ / K_min)^r` (mean `1/2`). -/
noncomputable def section6_paperMomentEcloseKmin
    (η ρ tLeft t r Δ : ℝ) : ℝ :=
  section6_paperMomentEclose η ρ t r
    (section6_paperMomentDeltaPrimeKmin ρ r tLeft η Δ)

/-- `Eclose` at the deficit parameter `δ' = (Δ / K_min)^r` for mean `μ`. -/
noncomputable def section6_paperMomentEcloseKmin_of_mean
    (μ η ρ tLeft t r Δ : ℝ) : ℝ :=
  section6_paperMomentEclose η ρ t r
    (section6_paperMomentDeltaPrimeKmin_of_mean ρ r tLeft μ η Δ)

/-!
## `closeTR` witnesses: coarse and paper versions

The paper uses `closeTR := (Eclose)^(1/(1+α))`. The coarse version uses the larger
quantity `(Eclose + sqrt Eclose)^(1/(1+α))`, which simplifies some monotonicity steps.
-/

/-- The paper closeness `Eclose^(1/(1+α))` at `δ' = (Δ / K_min)^r` (mean `1/2`). -/
noncomputable def section6_paperMomentCloseTRKmin_paper
    (η ρ tLeft t r α Δ : ℝ) : ℝ :=
  section6_paperMomentCloseTR_paper η ρ t r
    (section6_paperMomentDeltaPrimeKmin ρ r tLeft η Δ) α

/-- The paper closeness `Eclose^(1/(1+α))` at `δ' = (Δ / K_min)^r` for mean `μ`. -/
noncomputable def section6_paperMomentCloseTRKmin_paper_of_mean
    (μ η ρ tLeft t r α Δ : ℝ) : ℝ :=
  section6_paperMomentCloseTR_paper η ρ t r
    (section6_paperMomentDeltaPrimeKmin_of_mean ρ r tLeft μ η Δ) α

/-- The coarse closeness `(Eclose + √Eclose)^(1/(1+α))` at `δ' = (Δ / K_min)^r` (mean `1/2`). -/
noncomputable def section6_paperMomentCloseTRKmin
    (η ρ tLeft t r α Δ : ℝ) : ℝ :=
  section6_paperMomentCloseTR η ρ t r
    (section6_paperMomentDeltaPrimeKmin ρ r tLeft η Δ) α

/-- The coarse closeness `(Eclose + √Eclose)^(1/(1+α))` at `δ' = (Δ / K_min)^r` for mean `μ`. -/
noncomputable def section6_paperMomentCloseTRKmin_of_mean
    (μ η ρ tLeft t r α Δ : ℝ) : ℝ :=
  section6_paperMomentCloseTR η ρ t r
    (section6_paperMomentDeltaPrimeKmin_of_mean ρ r tLeft μ η Δ) α

lemma section6_paperMomentEclose_nonneg
    (η ρ t r δPrime : ℝ) :
    0 ≤ section6_paperMomentEclose η ρ t r δPrime := by
  unfold section6_paperMomentEclose
  refine add_nonneg (Real.sqrt_nonneg _) ?_
  refine mul_nonneg ?_ ?_
  · exact inv_nonneg.2 (Real.sqrt_nonneg _)
  · refine mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

lemma section6_paperMomentCloseTRKmin_nonneg
    (η ρ tLeft t r α Δ : ℝ) :
    0 ≤ section6_paperMomentCloseTRKmin η ρ tLeft t r α Δ := by
  unfold section6_paperMomentCloseTRKmin section6_paperMomentCloseTR
  refine Real.rpow_nonneg ?_ _
  refine add_nonneg ?_ (Real.sqrt_nonneg _)
  exact section6_paperMomentEclose_nonneg (η := η) (ρ := ρ) (t := t) (r := r)
    (δPrime := section6_paperMomentDeltaPrimeKmin ρ r tLeft η Δ)

/-- The small-`s` set witness `smallSSetWitnessMeanHalf tLeft ε δ` with the coarse closeness
`ε = section6_paperMomentCloseTRKmin ...`. -/
noncomputable def section6_paperMomentSmallSWitnessMeanHalf
    (η ρ tLeft t r α Δ δ : ℝ) : ℝ :=
  smallSSetWitnessMeanHalf tLeft
    (section6_paperMomentCloseTRKmin η ρ tLeft t r α Δ) δ

/-!
## Paper witnesses (no `Eclose + sqrt Eclose`)

These use `section6_paperMomentCloseTR_paper` (partial pull-back on `L²`-squared errors).
-/

/-- The small-`s` set witness `smallSSetWitnessMeanHalf tLeft ε δ` with the paper closeness
`ε = section6_paperMomentCloseTRKmin_paper ...`. -/
noncomputable def section6_paperMomentSmallSWitnessMeanHalf_paper
    (η ρ tLeft t r α Δ δ : ℝ) : ℝ :=
  smallSSetWitnessMeanHalf tLeft
    (section6_paperMomentCloseTRKmin_paper η ρ tLeft t r α Δ) δ

/-- The small-`s` set witness for two sets of measure `μ`, with the paper closeness for mean
`μ`. -/
noncomputable def section6_paperMomentSmallSWitness_paper_of_mean
    (μ η ρ tLeft t r α Δ δ : ℝ) : ℝ :=
  smallSSetWitness tLeft μ μ
    (section6_paperMomentCloseTRKmin_paper_of_mean μ η ρ tLeft t r α Δ) δ

/-- The same-time witness: the coarse closeness at base time `t₀ = -log ρ`, exponent
`r = section6_paperR ρ` and transferred deficit `Δ = section6_paperDelta α ρ δ η`. -/
noncomputable def section6_paperSameTimeWitness
    (η ρ t α δ : ℝ) : ℝ :=
  section6_paperMomentCloseTRKmin η ρ
    (section6_paperBaseTime ρ) t (section6_paperR ρ) α
    (section6_paperDelta α ρ δ η)

/-!
## Mixed-η variants

In the set theorem, Section 6 is run with the regularization error `ηreg := min η (1/4)`, while
the transferred deficit `Δ := section6_paperDelta α ρ δ η` is built from the given `η`.

These definitions name the witnesses that appear in the theorems of
`Gaussian.RobustBorell.Sets.ExplicitTimeReversal.Main` and the modules it imports.
-/

/-- The same-time witness (coarse closeness) with regularization error `min η (1/4)` and
deficit `Δ` built from `η`. -/
noncomputable def section6_paperSameTimeWitnessKminMixed
    (η ρ t α δ : ℝ) : ℝ :=
  section6_paperMomentCloseTRKmin (min η (1 / 4 : ℝ)) ρ
    (section6_paperBaseTime ρ) t (section6_paperR ρ) α
    (section6_paperDelta α ρ δ η)

/-- The same-time witness (paper closeness) with regularization error `min η (1/4)` and
deficit `Δ` built from `η`. -/
noncomputable def section6_paperSameTimeWitnessKminMixed_paper
    (η ρ t α δ : ℝ) : ℝ :=
  section6_paperMomentCloseTRKmin_paper (min η (1 / 4 : ℝ)) ρ
    (section6_paperBaseTime ρ) t (section6_paperR ρ) α
    (section6_paperDelta α ρ δ η)

/-- The same-time witness (paper closeness) for mean `μ`, with regularization error
`min η (μ(1-μ))` and deficit `Δ` built from `η`. -/
noncomputable def section6_paperSameTimeWitnessKminMixed_paper_of_mean
    (μ η ρ t α δ : ℝ) : ℝ :=
  section6_paperMomentCloseTRKmin_paper_of_mean μ (min η (μ * (1 - μ))) ρ
    (section6_paperBaseTime ρ) t (section6_paperR ρ) α
    (section6_paperDelta α ρ δ η)

/-- The small-`s` witness (coarse closeness) at base time `t₀ = -log ρ`, with
`r = section6_paperR ρ` and `Δ = section6_paperDelta α ρ δ η`. -/
noncomputable def section6_paperSmallSWitness
    (η ρ t α δ : ℝ) : ℝ :=
  section6_paperMomentSmallSWitnessMeanHalf η ρ
    (section6_paperBaseTime ρ) t (section6_paperR ρ) α
    (section6_paperDelta α ρ δ η) δ

/-- The small-`s` witness (coarse closeness) with regularization error `min η (1/4)`. -/
noncomputable def section6_paperSmallSWitnessKminMixed
    (η ρ t α δ : ℝ) : ℝ :=
  section6_paperMomentSmallSWitnessMeanHalf (min η (1 / 4 : ℝ)) ρ
    (section6_paperBaseTime ρ) t (section6_paperR ρ) α
    (section6_paperDelta α ρ δ η) δ

/-- The small-`s` witness (paper closeness) with regularization error `min η (1/4)`. -/
noncomputable def section6_paperSmallSWitnessKminMixed_paper
    (η ρ t α δ : ℝ) : ℝ :=
  section6_paperMomentSmallSWitnessMeanHalf_paper (min η (1 / 4 : ℝ)) ρ
    (section6_paperBaseTime ρ) t (section6_paperR ρ) α
    (section6_paperDelta α ρ δ η) δ

/-- The small-`s` witness (paper closeness) for mean `μ`, with regularization error
`min η (μ(1-μ))`. -/
noncomputable def section6_paperSmallSWitnessKminMixed_paper_of_mean
    (μ η ρ t α δ : ℝ) : ℝ :=
  section6_paperMomentSmallSWitness_paper_of_mean μ (min η (μ * (1 - μ))) ρ
    (section6_paperBaseTime ρ) t (section6_paperR ρ) α
    (section6_paperDelta α ρ δ η) δ

/-- The time-reversal bound `8 · max w ((e^{2t₀} - 1)^{1/4} · √w)` at the same-time witness
`w = section6_paperSameTimeWitness η ρ t α δ`. -/
noncomputable def section6_paperSameTimeBound
    (η ρ t α δ : ℝ) : ℝ :=
  8 * max (section6_paperSameTimeWitness η ρ t α δ)
    ((Real.exp (2 * section6_paperBaseTime ρ) - 1) ^ ((1 : ℝ) / 4) *
      Real.sqrt (section6_paperSameTimeWitness η ρ t α δ))

/-- The time-reversal bound `8 · max w ((e^{2t₀} - 1)^{1/4} · √w)` at the mixed-η same-time
witness `w = section6_paperSameTimeWitnessKminMixed η ρ t α δ`. -/
noncomputable def section6_paperSameTimeBoundKminMixed
    (η ρ t α δ : ℝ) : ℝ :=
  8 * max (section6_paperSameTimeWitnessKminMixed η ρ t α δ)
    ((Real.exp (2 * section6_paperBaseTime ρ) - 1) ^ ((1 : ℝ) / 4) *
      Real.sqrt (section6_paperSameTimeWitnessKminMixed η ρ t α δ))

/-- The time-reversal bound `8 · max w ((e^{2t₀} - 1)^{1/4} · √w)` at the small-`s` witness
`w = section6_paperSmallSWitness η ρ t α δ`. -/
noncomputable def section6_paperSmallSBound
    (η ρ t α δ : ℝ) : ℝ :=
  8 * max (section6_paperSmallSWitness η ρ t α δ)
    ((Real.exp (2 * section6_paperBaseTime ρ) - 1) ^ ((1 : ℝ) / 4) *
      Real.sqrt (section6_paperSmallSWitness η ρ t α δ))

/-- The time-reversal bound `8 · max w ((e^{2t₀} - 1)^{1/4} · √w)` at the mixed-η small-`s`
witness `w = section6_paperSmallSWitnessKminMixed η ρ t α δ`. -/
noncomputable def section6_paperSmallSBoundKminMixed
    (η ρ t α δ : ℝ) : ℝ :=
  8 * max (section6_paperSmallSWitnessKminMixed η ρ t α δ)
    ((Real.exp (2 * section6_paperBaseTime ρ) - 1) ^ ((1 : ℝ) / 4) *
      Real.sqrt (section6_paperSmallSWitnessKminMixed η ρ t α δ))

end

end Gaussian.RobustBorell
