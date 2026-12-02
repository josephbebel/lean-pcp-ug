import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Lower semicontinuity of thickening measures

`thickening_measure_lowerSemicontinuous`: the Gaussian measure of `s`-thickenings is lower
semicontinuous along a sequence of sets whose thickenings satisfy a liminf inclusion.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical


/-- Lower semicontinuity of thickening measures under a liminf inclusion: if
`thickening s A ⊆ liminf_k thickening s A_k`, then
`γ(thickening s A) ≤ liminf_k γ(thickening s A_k)` for the standard Gaussian measure `γ` on
`Fin n → ℝ` (with its default sup metric).

The proof combines monotonicity of measure with `μ(liminf E_k) ≤ liminf μ(E_k)`. The inclusion is
a hypothesis; it does not follow from convergence in measure `γ(A_k ∆ A) → 0`. -/
lemma thickening_measure_lowerSemicontinuous {n : ℕ}
    (A : Set (Fin n → ℝ)) (As : ℕ → Set (Fin n → ℝ)) (s : ℝ)
    (hthick :

      Metric.thickening s A ⊆ Filter.liminf (fun k => Metric.thickening s (As k)) Filter.atTop) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    μn (Metric.thickening s A) ≤ Filter.liminf (fun k => μn (Metric.thickening s (As k))) Filter.atTop := by
  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  -- Monotonicity of measure under the inclusion hypothesis
  have h_mono₁ :
      μn (Metric.thickening s A) ≤
        μn (Filter.liminf (fun k => Metric.thickening s (As k)) Filter.atTop) :=
    MeasureTheory.measure_mono (by
      simpa [μn] using hthick)

  -- `μ(liminf E_k) ≤ liminf μ(E_k)` (Fatou's lemma for sets)
  have h_mono₂ :
      μn (Filter.liminf (fun k => Metric.thickening s (As k)) Filter.atTop) ≤
        Filter.liminf (fun k => μn (Metric.thickening s (As k))) Filter.atTop := by
    -- Rewrite the set liminf as `⋃ n, ⋂ i ≥ n, E i` and use continuity from below.
    let E : ℕ → Set (Fin n → ℝ) := fun k => Metric.thickening s (As k)
    have h_liminf_set :
        Filter.liminf E Filter.atTop = ⨆ n : ℕ, ⨅ i ≥ n, E i := by
      simpa using (Filter.liminf_eq_iSup_iInf_of_nat (u := E))
    have h_liminf_meas :
        Filter.liminf (fun k => μn (E k)) Filter.atTop = ⨆ n : ℕ, ⨅ i ≥ n, μn (E i) := by
      simpa using (Filter.liminf_eq_iSup_iInf_of_nat (u := fun k => μn (E k)))
    -- Define the increasing tail intersections.
    let T : ℕ → Set (Fin n → ℝ) := fun n => ⋂ i : ℕ, ⋂ (_ : i ≥ n), E i
    have hT_mono : Monotone T := by
      intro a b hab x hx
      -- membership in `T` means membership in every tail event
      have hx' : ∀ i : ℕ, a ≤ i → x ∈ E i := by
        simpa [T] using hx
      have hx'' : ∀ i : ℕ, b ≤ i → x ∈ E i := by
        intro i hi
        exact hx' i (le_trans hab hi)
      simpa [T] using hx''
    have hμT_le : ∀ n : ℕ, μn (T n) ≤ ⨅ i ≥ n, μn (E i) := by
      intro n
      refine le_iInf fun i => ?_
      refine le_iInf fun hi => ?_
      have hTi : T n ⊆ E i := by
        intro x hx
        have hx' : ∀ j : ℕ, n ≤ j → x ∈ E j := by
          simpa [T] using hx
        exact hx' i hi
      exact MeasureTheory.measure_mono hTi
    -- `μ(liminf E)` = sup_n μ(T n) ≤ sup_n inf_{i≥n} μ(E i) = liminf μ(E i)
    have h1 : μn (Filter.liminf E Filter.atTop) = ⨆ n : ℕ, μn (T n) := by
      -- Expand `liminf` and use continuity from below for the increasing family `T`.
      rw [h_liminf_set]
      -- `⨆ n, ⨅ i ≥ n, E i` is the same set as `⋃ n, T n`.
      have hT_eq : (fun n : ℕ => ⨅ i ≥ n, E i) = fun n : ℕ => T n := by
        funext n
        -- `iInf` on sets is intersection
        simp [T, Set.iInf_eq_iInter]
      -- Now use continuity from below.
      simpa [hT_eq, Set.iSup_eq_iUnion] using (hT_mono.measure_iUnion (μ := μn) (s := T))
    rw [h1, h_liminf_meas]
    refine iSup_le fun n => ?_
    exact le_trans (hμT_le n) (le_iSup (fun n => ⨅ i ≥ n, μn (E i)) n)

  exact le_trans h_mono₁ h_mono₂
end Gaussian
