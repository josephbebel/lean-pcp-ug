import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.Main

/-!
# Consequences of the time-reversal form of the robust Borell inequality for sets

For a set `A` whose noise stability is within `δ` of Borell's bound:

* `robust_gaussian_stability_set_paperSharp_of_eta_timeRev_of_alpha_explicitBranchWitness` (and
  its `_of_mean` form) restates the three-case conclusion of the time-reversal argument, with the
  explicit error dropped;
* `robust_gaussian_stability_set_paperSharp_of_eta_timeRev` (and its `_of_mean` form) keeps only
  the bound `γ(A △ B) ≤ 8 max(ε, (e^{2t} - 1)^{1/4} √ε)` for a halfspace `B` with `γ(B) = γ(A)`.

In these statements the error `εcloseTR` or `ε` is existentially quantified with no constraint,
so they carry no quantitative information: `ε = 1` satisfies the last bound for any halfspace.
The statements in which the error is fixed by an explicit formula are
`robust_gaussian_stability_set_paperSharp_of_eta_timeRev_of_alpha_explicitBranchWitnessKminMixed`
and, after a change of correlation,
`robust_gaussian_stability_set_change_rho_explicitBranchWitnessKminMixed`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-- For `γ(A) = μ ∈ (0,1)` and noise stability at least `J(μ, μ; ρ) - δ`: a halfspace `B` with
`γ(B) = μ`, a time `t₀ ∈ (t, (1 + α) t)` with `t = -log ρ`, a shift `s ≥ 0` and some `εcloseTR`
satisfying one of the three cases of `ExplicitTimeReversalWitnessOfMean`. Since `εcloseTR` is
unconstrained, the third case holds for large `εcloseTR`, so the statement has no quantitative
content. -/
theorem robust_gaussian_stability_set_paperSharp_of_eta_timeRev_of_alpha_explicitBranchWitness_of_mean
    (μ α : ℝ) (hμIoo : μ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α)
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hμ : gaussianMeasure' n A = μ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt :
      gaussianNoiseStabilitySet (n := n) A ρ ≥ borellJ μ μ ρ - δ)
    (η : ℝ) (hη : 0 < η) :
    ∃ (a : Fin n → ℝ) (b t₀ s εcloseTR : ℝ),
      section6_paperBaseTime ρ < t₀ ∧
      t₀ < section6_paperTopTime α ρ ∧
      0 ≤ s ∧
      gaussianMeasure' n ({x | ∑ i : Fin n, a i * x i ≥ b}) = μ ∧
      ((s = 0 ∧
          l2Dist (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) (gaussianIndicator (n := n) A))
              (ornsteinUhlenbeck' n ((section6_paperBaseTime ρ) + s)
                (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
            εcloseTR ∧
          gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤
            8 * max εcloseTR
              ((Real.exp (2 * section6_paperBaseTime ρ) - 1) ^ ((1 : ℝ) / 4) *
                Real.sqrt εcloseTR)) ∨
        ((0 < s ∧
            l2Dist (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) (gaussianIndicator (n := n) A))
                (ornsteinUhlenbeck' n ((section6_paperBaseTime ρ) + s)
                  (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
              εcloseTR ∧
            gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤
              8 * max
                (smallSSetWitness (section6_paperBaseTime ρ) μ μ εcloseTR δ)
                ((Real.exp (2 * section6_paperBaseTime ρ) - 1) ^ ((1 : ℝ) / 4) *
                    Real.sqrt (smallSSetWitness (section6_paperBaseTime ρ) μ μ εcloseTR δ)))) ∨
            (gaussianNoiseStabilitySet (n := n) A ρ ≤ borellJ μ μ ρ + εcloseTR ∧
              gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤ 1)) := by
  classical
  rcases
      robust_gaussian_stability_set_paperSharp_of_eta_timeRev_of_alpha_explicitBranchWitnessKminMixed_of_mean
        (n := n) (μ := μ) (α := α) (hμIoo := hμIoo) (hα := hα)
        (A := A) (hA := hA) (hμ := hμ) (ρ := ρ) (hρ := hρ)
        (δ := δ) (hδ := hδ) (h_near_opt := h_near_opt) (η := η) (hη := hη)
    with ⟨t₀, hW⟩
  rcases hW with ⟨a, b, s, εcloseTR, ht₀_left, ht₀_right, hs_nonneg, hμB, hbranch⟩
  exact ⟨a, b, t₀, s, εcloseTR, ht₀_left, ht₀_right, hs_nonneg, hμB, hbranch⟩

/-- For `γ(A) = μ ∈ (0,1)` and noise stability at least `J(μ, μ; ρ) - δ`, there are a halfspace
`B` with `γ(B) = μ` and some `ε` with `γ(A △ B) ≤ 8 max(ε, (e^{2t} - 1)^{1/4} √ε)`,
`t = -log ρ`. As `ε` is unconstrained, this holds trivially with `ε = 1`. -/
theorem robust_gaussian_stability_set_paperSharp_of_eta_timeRev_of_mean
    (μ : ℝ) (hμIoo : μ ∈ Set.Ioo (0 : ℝ) 1)
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hμ : gaussianMeasure' n A = μ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt :
      gaussianNoiseStabilitySet (n := n) A ρ ≥ borellJ μ μ ρ - δ)
    (η : ℝ) (hη : 0 < η) :
    ∃ (a : Fin n → ℝ) (b ε : ℝ),
      gaussianMeasure' n ({x | ∑ i : Fin n, a i * x i ≥ b}) = μ ∧
      gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤
        8 * max ε
          ((Real.exp (2 * (-Real.log ρ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt ε) := by
  rcases
      robust_gaussian_stability_set_paperSharp_of_eta_timeRev_of_alpha_explicitBranchWitness_of_mean
        (n := n) (μ := μ) (α := (1 : ℝ)) (hμIoo := hμIoo) (hα := by norm_num)
        (A := A) (hA := hA) (hμ := hμ) (ρ := ρ) (hρ := hρ)
        (δ := δ) (hδ := hδ) (h_near_opt := h_near_opt) (η := η) (hη := hη) with
    ⟨a, b, t₀, s, εcloseTR, ht₀_left, ht₀_right, hs_nonneg, hμB, hbranch⟩
  rcases hbranch with hsame | hrest
  · rcases hsame with ⟨hs0, -, hbound⟩
    refine ⟨a, b, εcloseTR, hμB, ?_⟩
    simpa [section6_paperBaseTime] using hbound
  · rcases hrest with hsmall | hcoarse
    · rcases hsmall with ⟨hs, -, hbound⟩
      refine ⟨a, b, smallSSetWitness (section6_paperBaseTime ρ) μ μ εcloseTR δ, hμB, ?_⟩
      simpa [section6_paperBaseTime] using hbound
    · refine ⟨a, b, (1 : ℝ), hμB, ?_⟩
      have hRHS_ge_one :
          (1 : ℝ) ≤
            8 * max (1 : ℝ)
              ((Real.exp (2 * (-Real.log ρ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt (1 : ℝ)) := by
        have hmax :
            (1 : ℝ) ≤
              max (1 : ℝ)
                ((Real.exp (2 * (-Real.log ρ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt (1 : ℝ)) :=
          le_max_left _ _
        exact one_le_eight_mul_of_one_le hmax
      exact le_trans hcoarse.2 (by simpa using hRHS_ge_one)

/-- `robust_gaussian_stability_set_paperSharp_of_eta_timeRev_of_alpha_explicitBranchWitnessKminMixed`
without the equation fixing `εcloseTR`: for `γ(A) = 1/2`, a halfspace `B` with `γ(B) = 1/2`, a time
`t₀`, a shift `s ≥ 0` and some `εcloseTR` satisfying one of the three cases. -/
theorem robust_gaussian_stability_set_paperSharp_of_eta_timeRev_of_alpha_explicitBranchWitness
    (α : ℝ) (hα : 0 < α)
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hμ : gaussianMeasure' n A = 1/2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt :
      gaussianNoiseStabilitySet (n := n) A ρ ≥ borellJ (1/2) (1/2) ρ - δ)
    (η : ℝ) (hη : 0 < η) :
    ∃ (a : Fin n → ℝ) (b t₀ s εcloseTR : ℝ),
      section6_paperBaseTime ρ < t₀ ∧
      t₀ < section6_paperTopTime α ρ ∧
      0 ≤ s ∧
      gaussianMeasure' n ({x | ∑ i : Fin n, a i * x i ≥ b}) = (1 / 2 : ℝ) ∧
      ((s = 0 ∧
          l2Dist (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) (gaussianIndicator (n := n) A))
              (ornsteinUhlenbeck' n ((section6_paperBaseTime ρ) + s)
                (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
            εcloseTR ∧
          gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤
            8 * max εcloseTR
              ((Real.exp (2 * section6_paperBaseTime ρ) - 1) ^ ((1 : ℝ) / 4) *
                Real.sqrt εcloseTR)) ∨
        ((0 < s ∧
            l2Dist (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) (gaussianIndicator (n := n) A))
                (ornsteinUhlenbeck' n ((section6_paperBaseTime ρ) + s)
                  (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
              εcloseTR ∧
            gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤
              8 * max
                (smallSSetWitnessMeanHalf (section6_paperBaseTime ρ) εcloseTR δ)
                ((Real.exp (2 * section6_paperBaseTime ρ) - 1) ^ ((1 : ℝ) / 4) *
                    Real.sqrt (smallSSetWitnessMeanHalf (section6_paperBaseTime ρ) εcloseTR δ)))) ∨
            (gaussianNoiseStabilitySet (n := n) A ρ ≤ (1 / 4 : ℝ) + εcloseTR / 2 ∧
              gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤ 1)) := by
  classical
    rcases
        robust_gaussian_stability_set_paperSharp_of_eta_timeRev_of_alpha_explicitBranchWitnessKminMixed
          (n := n) (α := α) (hα := hα)
          (A := A) (hA := hA) (hμ := hμ) (ρ := ρ) (hρ := hρ)
          (δ := δ) (hδ := hδ) (h_near_opt := h_near_opt) (η := η) (hη := hη)
      with ⟨a, b, t₀, s, εcloseTR, ht₀_left, ht₀_right, hs_nonneg, hμB, hEq, hbranch⟩
    refine ⟨a, b, t₀, s, εcloseTR, ht₀_left, ht₀_right, hs_nonneg, hμB, ?_⟩
    rcases hbranch with hsame | hrest
    · left
      rcases hsame with ⟨hs0, hclose, hbound⟩
      refine ⟨hs0, hclose, hbound⟩
    · rcases hrest with hsmall | hcoarse
      · right
        left
        rcases hsmall with ⟨hspos, hclose, hbound⟩
        refine ⟨hspos, hclose, ?_⟩
        -- Rewrite the small-`s` bound using the value of `εcloseTR` (`hEq`).
        simpa [hEq, section6_paperSmallSWitnessKminMixed, section6_paperMomentSmallSWitnessMeanHalf,
          section6_paperSameTimeWitnessKminMixed] using hbound
      · right
        right
        exact hcoarse

/-- For `γ(A) = 1/2` and noise stability at least `J(1/2, 1/2; ρ) - δ`, there are a halfspace `B`
with `γ(B) = 1/2` and some `ε` with `γ(A △ B) ≤ 8 max(ε, (e^{2t} - 1)^{1/4} √ε)`, `t = -log ρ`.
As `ε` is unconstrained, this holds trivially with `ε = 1`. -/
theorem robust_gaussian_stability_set_paperSharp_of_eta_timeRev
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hμ : gaussianMeasure' n A = 1/2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt :
      gaussianNoiseStabilitySet (n := n) A ρ ≥ borellJ (1/2) (1/2) ρ - δ)
    (η : ℝ) (hη : 0 < η) :
    ∃ (a : Fin n → ℝ) (b ε : ℝ),
      gaussianMeasure' n ({x | ∑ i : Fin n, a i * x i ≥ b}) = (1 / 2 : ℝ) ∧
      gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤
        8 * max ε
          ((Real.exp (2 * (-Real.log ρ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt ε) := by
  rcases
      robust_gaussian_stability_set_paperSharp_of_eta_timeRev_of_alpha_explicitBranchWitness
        (n := n) (α := (1 : ℝ)) (hα := by norm_num)
        (A := A) (hA := hA) (hμ := hμ) (ρ := ρ) (hρ := hρ)
        (δ := δ) (hδ := hδ) (h_near_opt := h_near_opt) (η := η) (hη := hη) with
    ⟨a, b, t₀, s, εcloseTR, ht₀_left, ht₀_right, hs_nonneg, hμB, hbranch⟩
  rcases hbranch with hsame | hrest
  · rcases hsame with ⟨hs0, -, hbound⟩
    refine ⟨a, b, εcloseTR, hμB, ?_⟩
    simpa [section6_paperBaseTime] using hbound
  · rcases hrest with hsmall | hcoarse
    · rcases hsmall with ⟨hs, -, hbound⟩
      refine ⟨a, b, smallSSetWitnessMeanHalf (section6_paperBaseTime ρ) εcloseTR δ, hμB, ?_⟩
      simpa [section6_paperBaseTime] using hbound
    · refine ⟨a, b, (1 : ℝ), hμB, ?_⟩
      have hRHS_ge_one :
          (1 : ℝ) ≤
            8 * max (1 : ℝ)
              ((Real.exp (2 * (-Real.log ρ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt (1 : ℝ)) := by
        have hmax :
            (1 : ℝ) ≤
              max (1 : ℝ)
                ((Real.exp (2 * (-Real.log ρ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt (1 : ℝ)) :=
          le_max_left _ _
        exact one_le_eight_mul_of_one_le hmax
      exact le_trans hcoarse.2 (by simpa using hRHS_ge_one)

/-!
`robust_gaussian_stability_set_paperSharp_of_eta` (in
`Gaussian.RobustBorell.Assembly.CoarseSetPaperSharp`) derives from
`robust_gaussian_stability_set_paperSharp_of_eta_timeRev` a bound
`γ(A △ B) ≤ η + C * ((δ + η) / √(1-ρ))^(1/4)` in which `C` is chosen after `A`. This is weaker
than the paper's statement, where `C` is a constant.
-/

end

end Gaussian.RobustBorell
