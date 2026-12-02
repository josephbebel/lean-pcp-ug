import Gaussian.Perimeter.Coarea.LayerCake
import Gaussian.RobustBorell.Epigraph.LevelSetMeasurability

/-!
# The Ornstein–Uhlenbeck semigroup and the layer-cake formula

This file proves that for measurable `f : ℝⁿ → [0,1]`,

`P_t f = ∫_{u ∈ (0,1]} P_t 1_{f>u} du`

(`ornsteinUhlenbeck'_eq_integral_superlevelIndicator`). In the level-set argument of
Mossel–Neeman, *Robust optimality of Gaussian noise stability*, it relates the smoothed function
`P_t f` to the smoothed superlevel indicators `P_t 1_{f>u}`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "γn" =>
  (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))

/-- The layer-cake formula on `[0,1]`: for `0 ≤ a ≤ 1`, `∫_{(0,1]} 1[u < a] du = a`. -/
lemma integral_superlevelIndicator_eq
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (∫ u in Set.Ioc (0 : ℝ) 1, superlevelIndicator u a) = a := by
  -- Use the pointwise layer-cake identity with `b = 0`.
  have h :=
    abs_sub_eq_integral_superlevelIndicator (a := a) (b := (0 : ℝ))
      ha0 ha1 (by norm_num) (by norm_num)
  -- On `(0,1]`, `superlevelIndicator u 0 = 0`, hence the integrand is just `superlevelIndicator u a`.
  have h_integrand :
      (fun u : ℝ => |superlevelIndicator u a - superlevelIndicator u 0|) =ᵐ[
          MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
        fun u : ℝ => superlevelIndicator u a := by
    have hmem :
        ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)), u ∈ Set.Ioc (0 : ℝ) 1 := by
      simpa using
        (MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume) (s := Set.Ioc (0 : ℝ) 1)
          (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) 1)))
    filter_upwards [hmem] with u hu
    have hu0 : 0 < u := hu.1
    have hnot : ¬ u < (0 : ℝ) := not_lt.mpr (le_of_lt hu0)
    have hsup0 : superlevelIndicator u 0 = 0 := by simp [superlevelIndicator, hnot]
    have hnonneg : 0 ≤ superlevelIndicator u a := by
      by_cases h : u < a <;> simp [superlevelIndicator, h]
    simp [hsup0, abs_of_nonneg hnonneg]
  have h0 :
      (∫ u in Set.Ioc (0 : ℝ) 1, |superlevelIndicator u a - superlevelIndicator u 0|) =
        ∫ u in Set.Ioc (0 : ℝ) 1, superlevelIndicator u a := by
    simpa using MeasureTheory.integral_congr_ae h_integrand
  -- `|a-0| = a` since `0 ≤ a`.
  have habs : |a - 0| = a := by simpa using (abs_of_nonneg ha0)
  have habs' : |a| = a := abs_of_nonneg ha0
  have : a = ∫ u in Set.Ioc (0 : ℝ) 1, superlevelIndicator u a := by
    simpa [habs', h0] using h
  simpa using this.symm

/-- For measurable `f` with values in `[0,1]`,
`P_t f(x) = ∫_{u ∈ (0,1]} P_t 1_{f>u}(x) du`. -/
lemma ornsteinUhlenbeck'_eq_integral_superlevelIndicator
    (f : (Fin n → ℝ) → ℝ) (hf_meas : Measurable f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (t : ℝ) (x : Fin n → ℝ) :
    ornsteinUhlenbeck' n t f x =
      ∫ u in Set.Ioc (0 : ℝ) 1, ornsteinUhlenbeck' n t (gaussianIndicator (n := n) (superlevelSet (n := n) f u)) x := by
  classical
  simp [ornsteinUhlenbeck', gaussianNoiseOp]
  set ρ : ℝ := Real.exp (-t)
  set σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  let F : (Fin n → ℝ) × ℝ → ℝ := fun p =>
    gaussianIndicator (n := n) (superlevelSet (n := n) f p.2) (fun i => ρ * x i + σ * p.1 i)

  have hF_meas : Measurable F := by
    have hbase :
        Measurable (fun p : (Fin n → ℝ) × ℝ =>
          gaussianIndicator (n := n) (superlevelSet (n := n) f p.2) p.1) :=
      measurable_gaussianIndicator_superlevelSet_prod (n := n) (f := f) hf_meas
    have hT1 : Measurable fun p : (Fin n → ℝ) × ℝ => (fun i => ρ * x i + σ * p.1 i) := by
      refine Measurable.of_eval (fun i => ?_)
      have hp1i : Measurable fun p : (Fin n → ℝ) × ℝ => p.1 i :=
        (measurable_pi_apply i).comp measurable_fst
      exact (measurable_const.add (measurable_const.mul hp1i))
    have hT : Measurable fun p : (Fin n → ℝ) × ℝ =>
        ((fun i => ρ * x i + σ * p.1 i), p.2) := hT1.prodMk measurable_snd
    change Measurable
      ((fun p : (Fin n → ℝ) × ℝ =>
        gaussianIndicator (n := n) (superlevelSet (n := n) f p.2) p.1) ∘
          fun p : (Fin n → ℝ) × ℝ => ((fun i => ρ * x i + σ * p.1 i), p.2))
    exact hbase.comp hT

  have hF_int :
      MeasureTheory.Integrable (fun p : (Fin n → ℝ) × ℝ => F p)
        ((γn).prod (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    -- `F` is bounded by `1`, hence integrable on a finite measure space.
    refine MeasureTheory.Integrable.of_bound (C := (1 : ℝ)) ?_ ?_
    · exact hF_meas.aestronglyMeasurable
    · refine Filter.Eventually.of_forall ?_
      intro p
      by_cases hp : p.2 < f (fun i => ρ * x i + σ * p.1 i)
      · simp [F, gaussianIndicator, setIndicator', superlevelSet, hp]
      · simp [F, gaussianIndicator, setIndicator', superlevelSet, hp]

  -- Swap the `z`-integral and the `u`-integral.
  have h_swap :
      (∫ z : Fin n → ℝ, (∫ u in Set.Ioc (0 : ℝ) 1,
            gaussianIndicator (n := n) (superlevelSet (n := n) f u) (fun i => ρ * x i + σ * z i)) ∂γn) =
        ∫ u in Set.Ioc (0 : ℝ) 1, (∫ z : Fin n → ℝ,
            gaussianIndicator (n := n) (superlevelSet (n := n) f u) (fun i => ρ * x i + σ * z i) ∂γn) := by
    -- Fubini on `γⁿ × du|_(0,1]`
    simpa using
      (MeasureTheory.integral_integral_swap (μ := γn)
        (ν := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))
        (f := fun z u =>
          gaussianIndicator (n := n) (superlevelSet (n := n) f u) (fun i => ρ * x i + σ * z i))
        (by
          change MeasureTheory.Integrable
            (fun p : (Fin n → ℝ) × ℝ => F p)
            ((γn).prod (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
          simpa [F] using hF_int))

  -- For each `z`, the `u`-integral of the indicator equals `f(ρx+σz)` because `f ∈ [0,1]`.
  have h_point :
      ∀ z : Fin n → ℝ,
        (∫ u in Set.Ioc (0 : ℝ) 1,
          gaussianIndicator (n := n) (superlevelSet (n := n) f u) (fun i => ρ * x i + σ * z i)) =
          f (fun i => ρ * x i + σ * z i) := by
    intro z
    have hInd :
        ∀ u : ℝ,
          gaussianIndicator (n := n) (superlevelSet (n := n) f u) (fun i => ρ * x i + σ * z i) =
            superlevelIndicator u (f (fun i => ρ * x i + σ * z i)) := by
      intro u
      simp [gaussianIndicator, setIndicator', superlevelSet, superlevelIndicator]
      congr 1
    have ha0 : 0 ≤ f (fun i => ρ * x i + σ * z i) := (hf01 _).1
    have ha1 : f (fun i => ρ * x i + σ * z i) ≤ 1 := (hf01 _).2
    simpa [hInd] using
      (integral_superlevelIndicator_eq (a := f (fun i => ρ * x i + σ * z i)) ha0 ha1)

  calc
    (∫ z : Fin n → ℝ, f (fun i => ρ * x i + σ * z i) ∂γn)
        = ∫ z : Fin n → ℝ, (∫ u in Set.Ioc (0 : ℝ) 1,
            gaussianIndicator (n := n) (superlevelSet (n := n) f u) (fun i => ρ * x i + σ * z i)) ∂γn := by
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards with z
          symm
          exact h_point z
    _ = ∫ u in Set.Ioc (0 : ℝ) 1, (∫ z : Fin n → ℝ,
            gaussianIndicator (n := n) (superlevelSet (n := n) f u) (fun i => ρ * x i + σ * z i) ∂γn) := by
          simpa using h_swap

end

end Gaussian.RobustBorell
