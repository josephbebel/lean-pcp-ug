import Mathlib.Probability.Independence.Integration
open Finset

/-!
# The Lindeberg telescope

The hybrid `replaceOn x y s` uses the random variables `y i` on the coordinates `i ∈ s` and `x i`
off `s`. This file proves the telescoping inequality of the Lindeberg method: if inserting one
coordinate `k ∉ s` into `s` changes the expectation of `F` by at most `step k`, uniformly in `s`,
then passing from `x` (`s = ∅`) to `y` (`s = univ`) changes it by at most `∑ k, step k`.

It is applied with single-swap bounds such as `CubeGaussian.singleSwap_bound_poly_replaceOn`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory

noncomputable section

namespace LindebergTelescope

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

variable {n : ℕ}

/-- Replace coordinates on a finite set `s`: on `s` use `y`, off `s` use `x`. -/
def replaceOn (x y : Fin n → Ω → ℝ) (s : Finset (Fin n)) : Fin n → Ω → ℝ :=
  fun i ω => if i ∈ s then y i ω else x i ω

omit [MeasurableSpace Ω] in
@[simp] lemma replaceOn_empty (x y : Fin n → Ω → ℝ) :
    replaceOn (n := n) x y ∅ = x := by
  funext i ω
  simp [replaceOn]

omit [MeasurableSpace Ω] in
@[simp] lemma replaceOn_insert (x y : Fin n → Ω → ℝ) (s : Finset (Fin n)) (k : Fin n) :
    replaceOn (n := n) x y (insert k s) =
      fun i ω => if i = k then y i ω else replaceOn (n := n) x y s i ω := by
  funext i ω
  by_cases hik : i = k
  · subst hik
    simp [replaceOn]
  · simp [replaceOn, hik, Finset.mem_insert]

omit [IsProbabilityMeasure μ] in
/-- The Lindeberg telescope: if each insertion of a coordinate `k ∉ s` changes the expectation of
`F` by at most `step k`, uniformly over the set `s` of coordinates already replaced, then
`|E[F(replaceOn x y univ)] - E[F(replaceOn x y ∅)]| ≤ ∑ k, step k`. -/
theorem abs_integral_replaceOn_univ_sub_replaceOn_empty_le_sum
    (x y : Fin n → Ω → ℝ) (F : (Fin n → ℝ) → Ω → ℝ)
    (step : Fin n → ℝ)
    (hstep :
      ∀ (s : Finset (Fin n)) (k : Fin n), k ∉ s →
        |∫ ω, F (replaceOn (n := n) x y (insert k s) · ω) ω ∂μ
            - ∫ ω, F (replaceOn (n := n) x y s · ω) ω ∂μ|
          ≤ step k) :
    |∫ ω, F (replaceOn (n := n) x y (Finset.univ) · ω) ω ∂μ
        - ∫ ω, F (replaceOn (n := n) x y ∅ · ω) ω ∂μ|
      ≤ ∑ k : Fin n, step k := by
  classical
  -- Inductively build up `s` from `∅` to `univ`.
  have hmain :
      ∀ s : Finset (Fin n),
        |∫ ω, F (replaceOn (n := n) x y s · ω) ω ∂μ
            - ∫ ω, F (replaceOn (n := n) x y ∅ · ω) ω ∂μ|
          ≤ ∑ k ∈ s, step k := by
    intro s
    refine Finset.induction_on s ?h0 ?hstep_ind
    · simp
    · intro k s hk_not_mem hs_ind
      -- Use triangle inequality:
      --   |E[s∪{k}] - E[∅]| ≤ |E[s∪{k}] - E[s]| + |E[s] - E[∅]|.
      have htri :
          |(∫ ω, F (replaceOn (n := n) x y (insert k s) · ω) ω ∂μ
              - ∫ ω, F (replaceOn (n := n) x y ∅ · ω) ω ∂μ)|
            ≤
              |(∫ ω, F (replaceOn (n := n) x y (insert k s) · ω) ω ∂μ
                  - ∫ ω, F (replaceOn (n := n) x y s · ω) ω ∂μ)|
                +
              |(∫ ω, F (replaceOn (n := n) x y s · ω) ω ∂μ
                  - ∫ ω, F (replaceOn (n := n) x y ∅ · ω) ω ∂μ)| := by
        have :
            (∫ ω, F (replaceOn (n := n) x y (insert k s) · ω) ω ∂μ
                - ∫ ω, F (replaceOn (n := n) x y ∅ · ω) ω ∂μ)
              =
            (∫ ω, F (replaceOn (n := n) x y (insert k s) · ω) ω ∂μ
                - ∫ ω, F (replaceOn (n := n) x y s · ω) ω ∂μ)
              +
            (∫ ω, F (replaceOn (n := n) x y s · ω) ω ∂μ
                - ∫ ω, F (replaceOn (n := n) x y ∅ · ω) ω ∂μ) := by
          ring
        have hnorm :=
          norm_add_le
            (∫ ω, F (replaceOn (n := n) x y (insert k s) · ω) ω ∂μ
                - ∫ ω, F (replaceOn (n := n) x y s · ω) ω ∂μ)
            (∫ ω, F (replaceOn (n := n) x y s · ω) ω ∂μ
                - ∫ ω, F (replaceOn (n := n) x y ∅ · ω) ω ∂μ)
        simpa [Real.norm_eq_abs, this] using hnorm
      have h1 := hstep s k hk_not_mem
      have h2 := hs_ind
      have hsum :
          ∑ x_1 ∈ insert k s, step x_1 = step k + ∑ x_1 ∈ s, step x_1 := by
        simp [Finset.sum_insert, hk_not_mem]
      calc
        |∫ ω, F (replaceOn (n := n) x y (insert k s) · ω) ω ∂μ
            - ∫ ω, F (replaceOn (n := n) x y ∅ · ω) ω ∂μ|
            ≤ |∫ ω, F (replaceOn (n := n) x y (insert k s) · ω) ω ∂μ
                    - ∫ ω, F (replaceOn (n := n) x y s · ω) ω ∂μ|
                + |∫ ω, F (replaceOn (n := n) x y s · ω) ω ∂μ
                    - ∫ ω, F (replaceOn (n := n) x y ∅ · ω) ω ∂μ| := htri
        _ ≤ step k + ∑ x_1 ∈ s, step x_1 := by
              gcongr
        _ = ∑ x_1 ∈ insert k s, step x_1 := by simp [hsum]
  -- Apply the induction result to `s = univ` and rewrite `replaceOn ∅ = x`.
  have hfinal := hmain (Finset.univ : Finset (Fin n))
  simpa [replaceOn_empty] using hfinal

end LindebergTelescope

end
