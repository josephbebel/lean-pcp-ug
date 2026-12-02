import Gaussian.RobustBorell.PerLevel.SetLevelFromGMT
import Gaussian.RobustBorell.PerLevel.PoincareGMTFromPoincare
import Gaussian.NoiseStability.Indicator
import Gaussian.Halfspace.StrictNonstrict
import Gaussian.Perimeter.Boundary.FunctionalLimit
import Gaussian.Perimeter.GaussGreen

/-!
# Set-level Poincare limit lemmas

This file contains the GMT/Poincare limit lemmas used by the Section 6 strict-level set
comparison in `borell.tex`.

The end goal is to discharge the core strict-level pointwise inequality used by
`SetLevelPoincareFromGMT.setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAtIoo_of_core`:

`gaussianMeasure'( {f>u} △ H ) ≤ (1/(1-ρ)) * |gaussianBoundaryFunctional({f>u}, F)|`

for a *fixed target halfspace* `H` and a *single witness field* `F`, uniformly for
strict levels `u ∈ (0,1)`.

The long-term proof strategy is:
1. Approximate indicators of finite-perimeter sets by smooth functions.
2. Apply the sharp correlated Poincare inequality (`poincare_gradient_correlated`), in the
   `L²`-form proved in `PerLevelPoincareGMTFromPoincare.lean`.
3. Pass to the finite-perimeter limit, using Gauss–Green (perimeter measure + normal).

Only the nontrivial, proof-relevant sublemmas should live here; avoid wrapper/bridge lemmas.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

/-!
## Basic indicator algebra

For `0/1`-valued indicators, the squared `L²` distance is exactly the measure of the
symmetric difference.
-/

lemma gaussianMeasure'_symmDiff_eq_integral_gaussianIndicator_sub_sq
    (A B : Set (Rn(n))) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    gaussianMeasure' n (symmDiff A B) =
      ∫ x : Rn(n), (gaussianIndicator (n := n) A x - gaussianIndicator (n := n) B x) ^ 2 ∂gaussianPi n := by
  classical
  -- Reduce to `∫ 1_{A △ B} dγ = γ(A △ B)`.
  have hsq :
      (fun x : Rn(n) => (gaussianIndicator (n := n) A x - gaussianIndicator (n := n) B x) ^ 2) =
        gaussianIndicator (n := n) (symmDiff A B) :=
    funext (gaussianIndicator_sub_sq_eq_symmDiff (n := n) A B)
  have hsymm : MeasurableSet (symmDiff A B) := hA.symmDiff hB
  have hint :
      ∫ x : Rn(n), gaussianIndicator (n := n) (symmDiff A B) x ∂gaussianPi n =
        gaussianMeasure' n (symmDiff A B) := by
    -- `gaussianIndicator` is definitional equal to `Set.indicator` of `1`.
    -- Then `∫ 1_s dμ = μ.real s = (μ s).toReal`.
    simpa [gaussianMeasure', gaussianPi, gaussianIndicator, setIndicator', Set.indicator,
      MeasureTheory.Measure.real, hsymm] using
      (MeasureTheory.integral_indicator_one (μ := gaussianPi n) (s := symmDiff A B) hsymm)
  have hint' :
      gaussianMeasure' n (symmDiff A B) =
        ∫ x : Rn(n), gaussianIndicator (n := n) (symmDiff A B) x ∂gaussianPi n := by
    simpa using hint.symm
  calc
    gaussianMeasure' n (symmDiff A B) =
        ∫ x : Rn(n), gaussianIndicator (n := n) (symmDiff A B) x ∂gaussianPi n := hint'
    _ = ∫ x : Rn(n), (gaussianIndicator (n := n) A x - gaussianIndicator (n := n) B x) ^ 2 ∂gaussianPi n := by
          simp [hsq]

/-!
## P6-GMT-LIMIT: the real analytic limit step

The GMT/Poincare pipeline repeatedly needs the following pattern:

Given sets `Aseq k` approximating `A` in Gaussian symmetric difference, and a fixed field `F`,
we can pass inequalities of the form

`γ(Aseq k △ B) ≤ c * |BF(Aseq k, F)| + εk`

to the limit `k → ∞`, yielding

`γ(A △ B) ≤ c * |BF(A, F)|`.

This is the genuine “limit” step (not a wrapper): it is where the BV/Gauss–Green layer is used
to justify replacing smooth approximants by the target finite-perimeter set in the final
strict-level inequality.
-/

namespace BV

theorem gaussianMeasure'_symmDiff_le_of_tendsto_symmDiff_left
    (A B : Set (Rn(n))) (Aseq : ℕ → Set (Rn(n)))
    (htend : Filter.Tendsto (fun k : ℕ => gaussianMeasure' n (symmDiff (Aseq k) A)) Filter.atTop (nhds (0 : ℝ))) :
    Filter.Tendsto (fun k : ℕ => gaussianMeasure' n (symmDiff (Aseq k) B)) Filter.atTop
      (nhds (gaussianMeasure' n (symmDiff A B))) := by
  -- Use the triangle inequality both ways:
  -- `μ(Aseq△B) ≤ μ(Aseq△A) + μ(A△B)` and `μ(A△B) ≤ μ(A△Aseq) + μ(Aseq△B)`.
  have hle1 : ∀ k : ℕ,
      gaussianMeasure' n (symmDiff (Aseq k) B) ≤
        gaussianMeasure' n (symmDiff (Aseq k) A) + gaussianMeasure' n (symmDiff A B) := by
    intro k
    simpa [add_comm, add_left_comm, add_assoc] using
      (gaussianMeasure'_symmDiff_le_add (n := n) (A := Aseq k) (B := A) (C := B))
  have hle2 : ∀ k : ℕ,
      gaussianMeasure' n (symmDiff A B) ≤
        gaussianMeasure' n (symmDiff (Aseq k) A) + gaussianMeasure' n (symmDiff (Aseq k) B) := by
    intro k
    have := gaussianMeasure'_symmDiff_le_add (n := n) (A := A) (B := Aseq k) (C := B)
    -- `symmDiff A (Aseq k) = symmDiff (Aseq k) A`
    simpa [symmDiff_comm, add_comm, add_left_comm, add_assoc] using this
  -- Squeeze using `squeeze_zero'` on the difference.
  -- This is a standard `tendsto` proof: use order characterization in `ℝ`.
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  -- It suffices to show `‖μ(Aseq△B) - μ(A△B)‖ → 0`, and `‖·‖ = |·|` in `ℝ`.
  have hdiff_le : ∀ k : ℕ,
      |gaussianMeasure' n (symmDiff (Aseq k) B) - gaussianMeasure' n (symmDiff A B)| ≤
        gaussianMeasure' n (symmDiff (Aseq k) A) := by
    intro k
    have h1 : gaussianMeasure' n (symmDiff (Aseq k) B) - gaussianMeasure' n (symmDiff A B) ≤
        gaussianMeasure' n (symmDiff (Aseq k) A) := by
      have := hle1 k
      linarith
    have h2 : gaussianMeasure' n (symmDiff A B) - gaussianMeasure' n (symmDiff (Aseq k) B) ≤
        gaussianMeasure' n (symmDiff (Aseq k) A) := by
      have := hle2 k
      linarith
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have habs :
      Filter.Tendsto
          (fun k : ℕ => |gaussianMeasure' n (symmDiff (Aseq k) B) - gaussianMeasure' n (symmDiff A B)|)
          Filter.atTop (nhds (0 : ℝ)) := by
    refine squeeze_zero'
      (Filter.Eventually.of_forall (fun k => abs_nonneg _))
      (Filter.Eventually.of_forall (fun k => hdiff_le k))
      htend
  simpa [Real.norm_eq_abs] using habs

theorem setLevelPoincareGMT_limit_step
    (ρ : ℝ) (hρ : ρ < 1)
    (A B : Set (Rn(n))) (hA : MeasurableSet A) (_hB : MeasurableSet B)
    (F : GaussianTestField n)
    (Aseq : ℕ → Set (Rn(n))) (hAseq : ∀ k, MeasurableSet (Aseq k))
    (htendAA : Filter.Tendsto (fun k : ℕ => gaussianMeasure' n (symmDiff (Aseq k) A)) Filter.atTop (nhds (0 : ℝ)))
    (ε : ℕ → ℝ) (hε : Filter.Tendsto ε Filter.atTop (nhds (0 : ℝ)))
    (happrox :
      ∀ k : ℕ,
        gaussianMeasure' n (symmDiff (Aseq k) B) ≤
          (1 / (1 - ρ)) *
              |gaussianBoundaryFunctional (n := n) (A := Aseq k)
                  (F := (F : Rn(n) → Rn(n)))| + ε k) :
    gaussianMeasure' n (symmDiff A B) ≤
      (1 / (1 - ρ)) *
          |gaussianBoundaryFunctional (n := n) (A := A)
              (F := (F : Rn(n) → Rn(n)))| := by
  let c : ℝ := (1 / (1 - ρ))
  have hc_pos : 0 < c := by
    have : 0 < 1 - ρ := by linarith
    exact one_div_pos.2 this
  have hc_ne : c ≠ 0 := by linarith
  refine le_of_forall_pos_le_add ?_
  intro η hη
  have hη3 : 0 < η / 3 := by nlinarith
  have hη3' : 0 < η / (3 * c) := by
    have : 0 < (3 : ℝ) * c := by nlinarith [hc_pos]
    exact div_pos hη this
  -- 1) pick `K` so `μ(Aseq K △ A) ≤ η/3`
  have hAA_ev : ∀ᶠ k : ℕ in Filter.atTop, gaussianMeasure' n (symmDiff (Aseq k) A) < η / 3 := by
    have hmem : Set.Iio (η / 3) ∈ nhds (0 : ℝ) := Iio_mem_nhds hη3
    simpa [Filter.eventually_map] using (htendAA hmem)
  -- 2) pick `K` so `|ε K| ≤ η/3`
  have hε_ev : ∀ᶠ k : ℕ in Filter.atTop, |ε k| < η / 3 := by
    have hmem : Set.Iio (η / 3) ∈ nhds (0 : ℝ) := Iio_mem_nhds hη3
    -- `ε → 0` implies `|ε| → 0`
    have habs : Filter.Tendsto (fun k : ℕ => |ε k|) Filter.atTop (nhds (0 : ℝ)) := by
      have h := (continuous_abs.tendsto (0 : ℝ)).comp hε
      rw [abs_zero] at h
      exact h
    exact habs hmem
  -- 3) pick `K` so `|BF(Aseq K) - BF(A)| ≤ η/(3*c)`
  have htendBF :
      Filter.Tendsto
          (fun k : ℕ =>
            gaussianBoundaryFunctional (n := n) (A := Aseq k) (F := (F : Rn(n) → Rn(n))))
          Filter.atTop
          (nhds (gaussianBoundaryFunctional (n := n) (A := A) (F := (F : Rn(n) → Rn(n))))) :=
    BV.tendsto_gaussianBoundaryFunctional_of_tendsto_gaussianMeasure'_symmDiff
      (n := n) (A := A) hA (Aseq := Aseq) hAseq (F := F) htendAA
  have htendBF0 :
      Filter.Tendsto
          (fun k : ℕ =>
            ‖gaussianBoundaryFunctional (n := n) (A := Aseq k) (F := (F : Rn(n) → Rn(n))) -
              gaussianBoundaryFunctional (n := n) (A := A) (F := (F : Rn(n) → Rn(n)))‖)
          Filter.atTop (nhds (0 : ℝ)) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 htendBF)
  have hBF_ev :
      ∀ᶠ k : ℕ in Filter.atTop,
        |gaussianBoundaryFunctional (n := n) (A := Aseq k) (F := (F : Rn(n) → Rn(n))) -
            gaussianBoundaryFunctional (n := n) (A := A) (F := (F : Rn(n) → Rn(n)))| < η / (3 * c) := by
    have hmem : Set.Iio (η / (3 * c)) ∈ nhds (0 : ℝ) := Iio_mem_nhds hη3'
    -- rewrite `‖x‖` as `|x|`
    have : ∀ᶠ k : ℕ in Filter.atTop,
        ‖gaussianBoundaryFunctional (n := n) (A := Aseq k) (F := (F : Rn(n) → Rn(n))) -
            gaussianBoundaryFunctional (n := n) (A := A) (F := (F : Rn(n) → Rn(n)))‖ < η / (3 * c) := by
      exact htendBF0 hmem
    filter_upwards [this] with k hk
    simpa [Real.norm_eq_abs] using hk
  -- Choose a single `K` satisfying all three eventual bounds.
  rcases (Filter.eventually_atTop.1 (hAA_ev.and (hε_ev.and hBF_ev))) with ⟨K, hK⟩
  have hAAK : gaussianMeasure' n (symmDiff (Aseq K) A) < η / 3 := (hK K le_rfl).1
  have hεK : |ε K| < η / 3 := (hK K le_rfl).2.1
  have hBFK :
      |gaussianBoundaryFunctional (n := n) (A := Aseq K) (F := (F : Rn(n) → Rn(n))) -
          gaussianBoundaryFunctional (n := n) (A := A) (F := (F : Rn(n) → Rn(n)))| < η / (3 * c) :=
    (hK K le_rfl).2.2
  -- Transfer the LHS from `A` to `Aseq K`.
  have hμ :
      gaussianMeasure' n (symmDiff A B) ≤ gaussianMeasure' n (symmDiff (Aseq K) B) + η / 3 := by
    have htri := gaussianMeasure'_symmDiff_le_add (n := n) (A := A) (B := Aseq K) (C := B)
    have hAA : gaussianMeasure' n (symmDiff A (Aseq K)) = gaussianMeasure' n (symmDiff (Aseq K) A) := by
      simp [symmDiff_comm]
    have hAA_le : gaussianMeasure' n (symmDiff A (Aseq K)) ≤ η / 3 := by
      simpa [hAA] using le_of_lt hAAK
    linarith
  -- Bound the boundary functional term.
  have hBF_abs :
      |gaussianBoundaryFunctional (n := n) (A := Aseq K) (F := (F : Rn(n) → Rn(n)))| ≤
        |gaussianBoundaryFunctional (n := n) (A := A) (F := (F : Rn(n) → Rn(n)))| + η / (3 * c) := by
    have htri :
        |gaussianBoundaryFunctional (n := n) (A := Aseq K) (F := (F : Rn(n) → Rn(n)))| ≤
          |gaussianBoundaryFunctional (n := n) (A := Aseq K) (F := (F : Rn(n) → Rn(n))) -
              gaussianBoundaryFunctional (n := n) (A := A) (F := (F : Rn(n) → Rn(n)))| +
            |gaussianBoundaryFunctional (n := n) (A := A) (F := (F : Rn(n) → Rn(n)))| := by
      -- `x = (x - y) + y` then `|x| ≤ |x-y| + |y|`.
      set x : ℝ :=
        gaussianBoundaryFunctional (n := n) (A := Aseq K) (F := (F : Rn(n) → Rn(n)))
      set y : ℝ :=
        gaussianBoundaryFunctional (n := n) (A := A) (F := (F : Rn(n) → Rn(n)))
      have hx : x = (x - y) + y := by ring
      -- avoid `simp` on the large `x,y` expressions
      -- and use the standard triangle inequality for `abs`.
      simpa [x, y] using (show |x| ≤ |x - y| + |y| by
        rw [hx]
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using abs_add_le (x - y) y)
    calc
      |gaussianBoundaryFunctional (n := n) (A := Aseq K) (F := (F : Rn(n) → Rn(n)))|
          ≤ |gaussianBoundaryFunctional (n := n) (A := Aseq K) (F := (F : Rn(n) → Rn(n))) -
                gaussianBoundaryFunctional (n := n) (A := A) (F := (F : Rn(n) → Rn(n)))| +
              |gaussianBoundaryFunctional (n := n) (A := A) (F := (F : Rn(n) → Rn(n)))| := htri
      _ ≤ η / (3 * c) +
            |gaussianBoundaryFunctional (n := n) (A := A) (F := (F : Rn(n) → Rn(n)))| := by
            have hBFK' :
                |gaussianBoundaryFunctional (n := n) (A := Aseq K) (F := (F : Rn(n) → Rn(n))) -
                    gaussianBoundaryFunctional (n := n) (A := A) (F := (F : Rn(n) → Rn(n)))| ≤ η / (3 * c) :=
              le_of_lt hBFK
            linarith
      _ = |gaussianBoundaryFunctional (n := n) (A := A) (F := (F : Rn(n) → Rn(n)))| + η / (3 * c) := by
            ring
  have hBF_mul :
      c * |gaussianBoundaryFunctional (n := n) (A := Aseq K) (F := (F : Rn(n) → Rn(n)))| ≤
        c * |gaussianBoundaryFunctional (n := n) (A := A) (F := (F : Rn(n) → Rn(n)))| + η / 3 := by
    have hc_nonneg : 0 ≤ c := le_of_lt hc_pos
    have hmul := mul_le_mul_of_nonneg_left hBF_abs hc_nonneg
    -- `c * (η / (3*c)) = η/3`
    have : c * (η / (3 * c)) = η / 3 := by
      field_simp [hc_ne]
    nlinarith [hmul, this]
  have hε_le : ε K ≤ η / 3 := by
    have := lt_of_le_of_lt (le_abs_self (ε K)) hεK
    exact le_of_lt this
  have hstep := happrox K
  -- Combine.
  have : gaussianMeasure' n (symmDiff A B) ≤ c * |gaussianBoundaryFunctional (n := n) (A := A) (F := (F : Rn(n) → Rn(n)))| + η := by
    nlinarith [hμ, hstep, hBF_mul, hε_le]
  -- finalize
  simpa [c] using this

theorem setLevelPoincareGMT_limit_step_boundaryNormal
    (ρ : ℝ) (hρ : ρ < 1)
    (A B : Set (Rn(n))) (hA_meas : MeasurableSet A) (_hB : MeasurableSet B)
    (hA_per : HasFiniteGaussianPerimeter (n := n) A)
    (F : GaussianTestField n)
    (Aseq : ℕ → Set (Rn(n))) (hAseq_meas : ∀ k, MeasurableSet (Aseq k))
    (hAseq_per : ∀ k, HasFiniteGaussianPerimeter (n := n) (Aseq k))
    (htendAA : Filter.Tendsto (fun k : ℕ => gaussianMeasure' n (symmDiff (Aseq k) A)) Filter.atTop (nhds (0 : ℝ)))
    (ε : ℕ → ℝ) (hε : Filter.Tendsto ε Filter.atTop (nhds (0 : ℝ)))
    (happrox :
      ∀ k : ℕ,
        gaussianMeasure' n (symmDiff (Aseq k) B) ≤
          (1 / (1 - ρ)) *
              |BV.boundaryNormalIntegral (n := n) (A := Aseq k) (hA_meas := hAseq_meas k)
                  (hA := hAseq_per k) F| + ε k) :
    gaussianMeasure' n (symmDiff A B) ≤
      (1 / (1 - ρ)) *
          |BV.boundaryNormalIntegral (n := n) (A := A) (hA_meas := hA_meas) (hA := hA_per) F| := by
  have happrox' :
      ∀ k : ℕ,
        gaussianMeasure' n (symmDiff (Aseq k) B) ≤
          (1 / (1 - ρ)) *
              |gaussianBoundaryFunctional (n := n) (A := Aseq k) (F := (F : Rn(n) → Rn(n)))| + ε k := by
    intro k
    have habs :
        |BV.boundaryNormalIntegral (n := n) (A := Aseq k) (hA_meas := hAseq_meas k)
            (hA := hAseq_per k) F| =
          |gaussianBoundaryFunctional (n := n) (A := Aseq k) (F := (F : Rn(n) → Rn(n)))| := by
      simpa using
        (BV.abs_boundaryNormalIntegral_eq_abs_gaussianBoundaryFunctional (n := n)
          (A := Aseq k) (hA_meas := hAseq_meas k) (hA := hAseq_per k) F)
    simpa [habs] using happrox k
  have hlim :=
    setLevelPoincareGMT_limit_step (n := n) (ρ := ρ) (hρ := hρ)
      (A := A) (B := B) (hA := hA_meas) (_hB := _hB) (F := F)
      (Aseq := Aseq) (hAseq := hAseq_meas) (htendAA := htendAA)
      (ε := ε) (hε := hε) (happrox := happrox')
  have habsA :
      |gaussianBoundaryFunctional (n := n) (A := A) (F := (F : Rn(n) → Rn(n)))| =
        |BV.boundaryNormalIntegral (n := n) (A := A) (hA_meas := hA_meas) (hA := hA_per) F| := by
    simpa using
      (BV.abs_boundaryNormalIntegral_eq_abs_gaussianBoundaryFunctional (n := n)
        (A := A) (hA_meas := hA_meas) (hA := hA_per) F).symm
  simpa [habsA] using hlim

end BV

/-!
## Scope of the set-level limit

Smoothness and a `[0,1]` range alone cannot give a uniform superlevel-set comparison
against a fixed nontrivial halfspace: for `f = 1/2`, strict superlevel sets above
`1/2` are empty. The Section 6 argument needs the per-level perimeter measure and
measure-theoretic normal in its functional inequality. The limit theorem
takes the approximant inequality as a hypothesis.
-/

end Gaussian
