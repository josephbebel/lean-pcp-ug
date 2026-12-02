import Gaussian.NoiseStability.BorellDefs
import Gaussian.Measure.Basic
import Gaussian.NoiseStability.Indicator
import Gaussian.Borell.Crossing
import Gaussian.Halfspace.StrictNonstrict
import Gaussian.RobustBorell.Epigraph.FlipHead
import Gaussian.RobustBorell.Halfspace.FlipHead

/-!
# Perturbing a vertical halfspace

In the proof of the two-function robustness theorem of Mossel–Neeman, *Robust optimality of
Gaussian noise stability* (reused for one function), after obtaining a halfspace `B ⊆ ℝⁿ⁺¹` close
to the epigraph set, the authors say one may "slightly perturb `B`" so that it is non-vertical,
i.e. its normal has nonzero head coefficient.

This file proves the corresponding measure-theoretic fact
(`tendsto_gaussianMeasure'_symmDiff_halfspaceSet_update_head`): if `w ≠ 0` and `w 0 = 0`, then
replacing the head coefficient of `w` by `s (k+1)⁻¹` gives halfspaces whose Gaussian
symmetric difference with `{⟨w,y⟩ ≥ c}` has measure tending to `0` as `k → ∞`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory Filter

noncomputable section

namespace OneFunc

local notation3 "Rn(" n ")" => (Fin n → ℝ)

/-- The halfspace `{x | ∑ i, w i * x i ≥ c}` is measurable. -/
lemma measurableSet_halfspaceSet'
    {n : ℕ} (w : Fin n → ℝ) (c : ℝ) : MeasurableSet (halfspaceSet (n := n) w c) := by
  classical
  -- `halfspaceSet w c = {x | ∑ i, w i * x i ≥ c}`.
  unfold halfspaceSet
  have hlin : Measurable fun x : Rn(n) => ∑ i : Fin n, w i * x i := by
    refine Finset.measurable_sum _ (fun i _ => ?_)
    exact measurable_const.mul (measurable_pi_apply i)
  have hpre :
      {x : Rn(n) | ∑ i : Fin n, w i * x i ≥ c} =
        (fun x : Rn(n) => ∑ i : Fin n, w i * x i) ⁻¹' (Set.Ici c) := by
    ext x
    simp
  simpa [hpre] using (measurableSet_Ici.preimage hlin)

/-- The Gaussian measure of `A △ B` is the Gaussian integral of `(1_A - 1_B)²`. -/
lemma gaussianMeasure'_symmDiff_eq_integral_gaussianIndicator_sub_sq
    {n : ℕ} (A B : Set (Rn(n))) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    gaussianMeasure' n (symmDiff A B) =
      ∫ x : Rn(n), (gaussianIndicator (n := n) A x - gaussianIndicator (n := n) B x) ^ 2 ∂gaussianPi n := by
  classical
  have hsq :
      (fun x : Rn(n) => (gaussianIndicator (n := n) A x - gaussianIndicator (n := n) B x) ^ 2) =
        gaussianIndicator (n := n) (symmDiff A B) :=
    funext (gaussianIndicator_sub_sq_eq_symmDiff (n := n) A B)
  have hsymm : MeasurableSet (symmDiff A B) := hA.symmDiff hB
  have hint :
      ∫ x : Rn(n), gaussianIndicator (n := n) (symmDiff A B) x ∂gaussianPi n =
        gaussianMeasure' n (symmDiff A B) := by
    simpa [gaussianMeasure', gaussianPi, gaussianIndicator, setIndicator', Set.indicator,
      MeasureTheory.Measure.real, hsymm] using
      (MeasureTheory.integral_indicator_one (μ := gaussianPi n) (s := symmDiff A B) hsymm)
  calc
    gaussianMeasure' n (symmDiff A B)
        = ∫ x : Rn(n), gaussianIndicator (n := n) (symmDiff A B) x ∂gaussianPi n := hint.symm
    _ = ∫ x : Rn(n), (gaussianIndicator (n := n) A x - gaussianIndicator (n := n) B x) ^ 2 ∂gaussianPi n := by
        simp [hsq]

/-- If `w 0 = 0`, then for every `x` the linear forms of the normals with head coefficient
`s (k+1)⁻¹` converge to `∑ i, w i * x i` as `k → ∞`. -/
lemma halfspaceSet_update_head_tendsto_linearForm
    {n : ℕ} (w : Fin (n + 1) → ℝ) (x : Rn(n + 1)) (s : ℝ) (hw0 : w 0 = 0) :
    Tendsto (fun k : ℕ =>
        (∑ i : Fin (n + 1),
          (Function.update w 0 (s * ((k + 1 : ℝ)⁻¹))) i * x i))
      atTop
      (nhds (∑ i : Fin (n + 1), w i * x i)) := by
  -- Only the `i = 0` term varies with `k`, and `s * (k+1)⁻¹ → 0`.
  have htarget :
      (∑ i : Fin (n + 1), w i * x i) =
        w 0 * x 0 + ∑ i : Fin n, w (Fin.succ i) * x (Fin.succ i) := by
    simp [Fin.sum_univ_succ]
  have hsum (k : ℕ) :
      (∑ i : Fin (n + 1),
          (Function.update w 0 (s * ((k + 1 : ℝ)⁻¹))) i * x i) =
        (s * ((k + 1 : ℝ)⁻¹)) * x 0 + ∑ i : Fin n, w (Fin.succ i) * x (Fin.succ i) := by
    simp [Fin.sum_univ_succ, Function.update, Fin.succ_ne_zero, mul_assoc, mul_left_comm, mul_comm]
  have hinv : Tendsto (fun k : ℕ => ((k + 1 : ℝ)⁻¹ : ℝ)) atTop (nhds (0 : ℝ)) := by
    -- `k ↦ (k + 1 : ℝ)` tends to `+∞`, hence its inverse tends to `0`.
    have h_atTop : Tendsto (fun k : ℕ => (k + 1 : ℝ)) atTop atTop := by
      refine tendsto_atTop.2 ?_
      intro b
      rcases exists_nat_ge b with ⟨N, hN⟩
      refine (eventually_atTop.2 ⟨N, ?_⟩)
      intro n hn
      have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hb : b ≤ (n : ℝ) := le_trans hN hcast
      have hb' : b ≤ (n : ℝ) + 1 := by linarith
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hb'
    simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp h_atTop)
  have hhead : Tendsto (fun k : ℕ => (s * ((k + 1 : ℝ)⁻¹)) * x 0) atTop (nhds (0 : ℝ)) := by
    have h1 : Tendsto (fun k : ℕ => s * ((k + 1 : ℝ)⁻¹)) atTop (nhds (s * (0 : ℝ))) :=
      tendsto_const_nhds.mul hinv
    have h2 : Tendsto (fun k : ℕ => (s * ((k + 1 : ℝ)⁻¹)) * x 0) atTop (nhds ((s * (0 : ℝ)) * x 0)) :=
      h1.mul_const (x 0)
    simpa [mul_assoc] using h2
  have htail :
      Tendsto (fun _k : ℕ => ∑ i : Fin n, w (Fin.succ i) * x (Fin.succ i)) atTop
        (nhds (∑ i : Fin n, w (Fin.succ i) * x (Fin.succ i))) :=
    tendsto_const_nhds
  have hadd :
      Tendsto (fun k : ℕ =>
          (s * ((k + 1 : ℝ)⁻¹)) * x 0 + ∑ i : Fin n, w (Fin.succ i) * x (Fin.succ i)) atTop
        (nhds (0 + ∑ i : Fin n, w (Fin.succ i) * x (Fin.succ i))) :=
    hhead.add htail
  have hlim :
      0 + ∑ i : Fin n, w (Fin.succ i) * x (Fin.succ i) =
        ∑ i : Fin (n + 1), w i * x i := by
    simp [htarget, hw0]
  refine (hadd.congr' ?_).trans (by simp [hlim])
  refine (Filter.Eventually.of_forall ?_)
  intro k
  simp [hsum k]

/-- If `w ≠ 0` and `w 0 = 0`, then the Gaussian measure of the symmetric difference between
`{⟨w,y⟩ ≥ c}` and the halfspace whose normal has head coefficient `s (k+1)⁻¹` tends to `0` as
`k → ∞`. The proof applies dominated convergence; the boundary hyperplane `{⟨w,y⟩ = c}` is
Gaussian-null because `w ≠ 0`. -/
lemma tendsto_gaussianMeasure'_symmDiff_halfspaceSet_update_head
    {n : ℕ} (w : Fin (n + 1) → ℝ) (c : ℝ) (s : ℝ) (hw0 : w 0 = 0) (hw : w ≠ 0) :
    Tendsto
        (fun k : ℕ =>
          gaussianMeasure' (n + 1)
            (symmDiff
              (halfspaceSet (n := n + 1) w c)
              (halfspaceSet (n := n + 1) (Function.update w 0 (s * ((k + 1 : ℝ)⁻¹))) c)))
        atTop (nhds (0 : ℝ)) := by
  classical
  let μ : MeasureTheory.Measure (Rn(n + 1)) := gaussianPi (n + 1)
  have hA : MeasurableSet (halfspaceSet (n := n + 1) w c) :=
    measurableSet_halfspaceSet' (n := n + 1) w c
  have hB :
      ∀ k : ℕ,
        MeasurableSet
          (halfspaceSet (n := n + 1) (Function.update w 0 (s * ((k + 1 : ℝ)⁻¹))) c) := by
    intro k
    exact measurableSet_halfspaceSet' (n := n + 1) (Function.update w 0 (s * ((k + 1 : ℝ)⁻¹))) c
  -- Rewrite as an integral of a square-difference of `0/1`-valued indicators.
  have hsymm_eq (k : ℕ) :
      gaussianMeasure' (n + 1)
          (symmDiff
            (halfspaceSet (n := n + 1) w c)
            (halfspaceSet (n := n + 1) (Function.update w 0 (s * ((k + 1 : ℝ)⁻¹))) c)) =
        ∫ x : Rn(n + 1),
          (gaussianIndicator (n := n + 1) (halfspaceSet (n := n + 1) w c) x -
              gaussianIndicator (n := n + 1)
                (halfspaceSet (n := n + 1) (Function.update w 0 (s * ((k + 1 : ℝ)⁻¹))) c) x) ^ 2 ∂μ := by
    simpa [μ] using
      gaussianMeasure'_symmDiff_eq_integral_gaussianIndicator_sub_sq (n := n + 1)
        (A := halfspaceSet (n := n + 1) w c)
        (B := halfspaceSet (n := n + 1) (Function.update w 0 (s * ((k + 1 : ℝ)⁻¹))) c)
        hA (hB k)
  -- Boundary hyperplane where the limiting linear form equals `c`.
  let H : Set (Rn(n + 1)) := {x | ∑ i : Fin (n + 1), w i * x i = c}
  have hH0 : gaussianMeasure' (n + 1) H = 0 := by
    simpa [gaussianMeasure] using hyperplane_gaussianMeasure_zero (n := n + 1) w c hw
  have hH0_enn : (gaussianPi (n + 1)) H = 0 := by
    have hne : (gaussianPi (n + 1)) H ≠ ⊤ := MeasureTheory.measure_ne_top _ _
    have : ((gaussianPi (n + 1)) H).toReal = 0 := by
      simpa [gaussianMeasure', gaussianPi] using hH0
    rcases (ENNReal.toReal_eq_zero_iff ((gaussianPi (n + 1)) H)).1 this with h0 | htop
    · exact h0
    · exact False.elim (hne htop)
  -- Almost-everywhere convergence of the integrand to `0`.
  have h_ae :
      (∀ᵐ x : Rn(n + 1) ∂μ,
        Tendsto (fun k : ℕ =>
            (gaussianIndicator (n := n + 1) (halfspaceSet (n := n + 1) w c) x -
                gaussianIndicator (n := n + 1)
                  (halfspaceSet (n := n + 1) (Function.update w 0 (s * ((k + 1 : ℝ)⁻¹))) c) x) ^ 2)
          atTop (nhds (0 : ℝ))) := by
    have hxH : (∀ᵐ x : Rn(n + 1) ∂μ, x ∉ H) := by
      refine (MeasureTheory.ae_iff).2 ?_
      simpa [H]
    filter_upwards [hxH] with x hx
    have hconv := halfspaceSet_update_head_tendsto_linearForm (n := n) w x s hw0
    have hL_ne : (∑ i : Fin (n + 1), w i * x i) ≠ c := by
      intro hEq
      exact hx (by simpa [H] using hEq)
    have hsign :
        (∑ i : Fin (n + 1), w i * x i) < c ∨ c < (∑ i : Fin (n + 1), w i * x i) :=
      lt_or_gt_of_ne hL_ne
    cases hsign with
    | inl hlt =>
        have hev :
            ∀ᶠ k : ℕ in atTop,
              (∑ i : Fin (n + 1),
                (Function.update w 0 (s * ((k + 1 : ℝ)⁻¹))) i * x i) < c := by
          have : Set.Iio c ∈ nhds (∑ i : Fin (n + 1), w i * x i) := Iio_mem_nhds hlt
          exact hconv.eventually this
        have : ∀ᶠ k : ℕ in atTop,
            (gaussianIndicator (n := n + 1) (halfspaceSet (n := n + 1) w c) x -
                gaussianIndicator (n := n + 1)
                  (halfspaceSet (n := n + 1) (Function.update w 0 (s * ((k + 1 : ℝ)⁻¹))) c) x) ^ 2 = 0 := by
          rcases (eventually_atTop.1 hev) with ⟨K, hK⟩
          refine (eventually_atTop.2 ⟨K, ?_⟩)
          intro k hk
          have hk' := hK k hk
          have hxA : x ∉ halfspaceSet (n := n + 1) w c := by
            intro hxA
            have : c ≤ ∑ i : Fin (n + 1), w i * x i := by
              simpa [halfspaceSet] using hxA
            linarith
          have hxB :
              x ∉ halfspaceSet (n := n + 1) (Function.update w 0 (s * ((k + 1 : ℝ)⁻¹))) c := by
            intro hxB
            have : c ≤
                (∑ i : Fin (n + 1),
                  (Function.update w 0 (s * ((k + 1 : ℝ)⁻¹))) i * x i) := by
              simpa [halfspaceSet] using hxB
            linarith
          simp [gaussianIndicator, setIndicator', hxA, hxB]
        have hEq :
            (fun _k : ℕ => (0 : ℝ)) =ᶠ[atTop] fun k : ℕ =>
              (gaussianIndicator (n := n + 1) (halfspaceSet (n := n + 1) w c) x -
                    gaussianIndicator (n := n + 1)
                      (halfspaceSet (n := n + 1) (Function.update w 0 (s * ((k + 1 : ℝ)⁻¹))) c) x) ^ 2 := by
          refine this.mono ?_
          intro k hk
          simp [hk]
        exact tendsto_const_nhds.congr' hEq
    | inr hgt =>
        have hev :
            ∀ᶠ k : ℕ in atTop,
              c < (∑ i : Fin (n + 1),
                (Function.update w 0 (s * ((k + 1 : ℝ)⁻¹))) i * x i) := by
          have : Set.Ioi c ∈ nhds (∑ i : Fin (n + 1), w i * x i) := Ioi_mem_nhds hgt
          exact hconv.eventually this
        have : ∀ᶠ k : ℕ in atTop,
            (gaussianIndicator (n := n + 1) (halfspaceSet (n := n + 1) w c) x -
                gaussianIndicator (n := n + 1)
                  (halfspaceSet (n := n + 1) (Function.update w 0 (s * ((k + 1 : ℝ)⁻¹))) c) x) ^ 2 = 0 := by
          rcases (eventually_atTop.1 hev) with ⟨K, hK⟩
          refine (eventually_atTop.2 ⟨K, ?_⟩)
          intro k hk
          have hk' := hK k hk
          have hxA : x ∈ halfspaceSet (n := n + 1) w c := by
            have : c ≤ ∑ i : Fin (n + 1), w i * x i := le_of_lt hgt
            simpa [halfspaceSet] using this
          have hxB :
              x ∈ halfspaceSet (n := n + 1) (Function.update w 0 (s * ((k + 1 : ℝ)⁻¹))) c := by
            have : c ≤
                (∑ i : Fin (n + 1),
                  (Function.update w 0 (s * ((k + 1 : ℝ)⁻¹))) i * x i) := le_of_lt hk'
            simpa [halfspaceSet] using this
          simp [gaussianIndicator, setIndicator', hxA, hxB]
        have hEq :
            (fun _k : ℕ => (0 : ℝ)) =ᶠ[atTop] fun k : ℕ =>
              (gaussianIndicator (n := n + 1) (halfspaceSet (n := n + 1) w c) x -
                    gaussianIndicator (n := n + 1)
                      (halfspaceSet (n := n + 1) (Function.update w 0 (s * ((k + 1 : ℝ)⁻¹))) c) x) ^ 2 := by
          refine this.mono ?_
          intro k hk
          simp [hk]
        exact tendsto_const_nhds.congr' hEq
  -- Dominated convergence (`≤ 1`).
  have hdom :
      (∀ k : ℕ, (fun x : Rn(n + 1) =>
        ‖(gaussianIndicator (n := n + 1) (halfspaceSet (n := n + 1) w c) x -
            gaussianIndicator (n := n + 1)
              (halfspaceSet (n := n + 1) (Function.update w 0 (s * ((k + 1 : ℝ)⁻¹))) c) x) ^ 2‖)
        ≤ᵐ[μ] fun _x => (1 : ℝ)) := by
    intro k
    filter_upwards with x
    have h0 : 0 ≤
        (gaussianIndicator (n := n + 1) (halfspaceSet (n := n + 1) w c) x -
            gaussianIndicator (n := n + 1)
              (halfspaceSet (n := n + 1) (Function.update w 0 (s * ((k + 1 : ℝ)⁻¹))) c) x) ^ 2 := by
      exact sq_nonneg _
    have h1 :
        (gaussianIndicator (n := n + 1) (halfspaceSet (n := n + 1) w c) x -
            gaussianIndicator (n := n + 1)
              (halfspaceSet (n := n + 1) (Function.update w 0 (s * ((k + 1 : ℝ)⁻¹))) c) x) ^ 2 ≤ 1 := by
      by_cases hxA : x ∈ halfspaceSet (n := n + 1) w c <;>
        by_cases hxB :
            x ∈ halfspaceSet (n := n + 1) (Function.update w 0 (s * ((k + 1 : ℝ)⁻¹))) c <;>
        simp [gaussianIndicator, setIndicator', hxA, hxB]
    simpa [Real.norm_eq_abs, abs_of_nonneg h0] using h1
  have h_int : Integrable (fun _x : Rn(n + 1) => (1 : ℝ)) μ := by
    simp [μ]
  have htend :
      Tendsto (fun k : ℕ =>
        ∫ x : Rn(n + 1),
          (gaussianIndicator (n := n + 1) (halfspaceSet (n := n + 1) w c) x -
              gaussianIndicator (n := n + 1)
                (halfspaceSet (n := n + 1) (Function.update w 0 (s * ((k + 1 : ℝ)⁻¹))) c) x) ^ 2 ∂μ)
        atTop (nhds (0 : ℝ)) := by
    -- Apply dominated convergence with pointwise limit `0`.
    let F : ℕ → Rn(n + 1) → ℝ := fun k x =>
      (gaussianIndicator (n := n + 1) (halfspaceSet (n := n + 1) w c) x -
          gaussianIndicator (n := n + 1)
            (halfspaceSet (n := n + 1) (Function.update w 0 (s * ((k + 1 : ℝ)⁻¹))) c) x) ^ 2
    have hmeas : ∀ k : ℕ, AEStronglyMeasurable (F k) μ := by
      intro k
      have hmeasA :
          Measurable (gaussianIndicator (n := n + 1) (halfspaceSet (n := n + 1) w c)) :=
        (measurable_const.indicator hA)
      have hmeasB :
          Measurable (gaussianIndicator (n := n + 1)
            (halfspaceSet (n := n + 1) (Function.update w 0 (s * ((k + 1 : ℝ)⁻¹))) c)) :=
        (measurable_const.indicator (hB k))
      exact ((hmeasA.sub hmeasB).pow_const 2).aestronglyMeasurable
    have hbound : ∀ k : ℕ, ∀ᵐ x : Rn(n + 1) ∂μ, ‖F k x‖ ≤ (1 : ℝ) := by
      intro k
      filter_upwards with x
      by_cases hxA : x ∈ halfspaceSet (n := n + 1) w c <;>
        by_cases hxB :
          x ∈ halfspaceSet (n := n + 1) (Function.update w 0 (s * ((k + 1 : ℝ)⁻¹))) c <;>
        simp [F, gaussianIndicator, setIndicator', hxA, hxB]
    have hlim : ∀ᵐ x : Rn(n + 1) ∂μ, Tendsto (fun k : ℕ => F k x) atTop (nhds (0 : ℝ)) := by
      simpa [F] using h_ae
    simpa [F] using
      (MeasureTheory.tendsto_integral_of_dominated_convergence (μ := μ) (F := F)
        (f := fun _x : Rn(n + 1) => (0 : ℝ)) (bound := fun _x : Rn(n + 1) => (1 : ℝ))
        hmeas h_int hbound hlim)
  -- Translate back to `gaussianMeasure'`.
  have hrewrite :
      (fun k : ℕ =>
        ∫ x : Rn(n + 1),
          (gaussianIndicator (n := n + 1) (halfspaceSet (n := n + 1) w c) x -
              gaussianIndicator (n := n + 1)
                (halfspaceSet (n := n + 1) (Function.update w 0 (s * ((k + 1 : ℝ)⁻¹))) c) x) ^ 2 ∂μ) =
        fun k : ℕ =>
          gaussianMeasure' (n + 1)
            (symmDiff
              (halfspaceSet (n := n + 1) w c)
              (halfspaceSet (n := n + 1) (Function.update w 0 (s * ((k + 1 : ℝ)⁻¹))) c)) := by
    funext k
    symm
    exact hsymm_eq k
  simpa [hrewrite] using htend

end OneFunc

end

end Gaussian.RobustBorell
